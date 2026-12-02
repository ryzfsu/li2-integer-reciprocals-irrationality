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
def q11EdgeS004G016082F03U : Rat := ((15124328609351658 : Rat) / 2695360683038125)
def q11EdgeS004G016082F03LogArgument : Rat := ((930543628601666903349761157911481 : Rat) / 29059876846670990964320814062500)
def q11EdgeS004G016082F03AtanArgument : Rat := ((10082885739567772 : Rat) / 1314972119140625)
theorem q11EdgeS004G016082F03U_exact : q11EdgeS004G016082X + frequencyEdge 3 = q11EdgeS004G016082F03U := by
  have hBridge1 : q11EdgeS004G016082X = N3.frac (11381132437436441) (5390721366076250) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5390721366076250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2695360683038125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11381132437436441 : Int) * 2 + (7 : Int) * 5390721366076250) * (2695360683038125 : Int) = (15124328609351658 : Int) * 5390721366076250 * 2 := rfl
  have hBridge7 : (q11EdgeS004G016082X + frequencyEdge 3) = N3.frac (15124328609351658) (2695360683038125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G016082F03U = N3.frac (15124328609351658) (2695360683038125) := rfl
  have hInt9 : (2695360683038125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2695360683038125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15124328609351658 : Int) * 2695360683038125 = (15124328609351658 : Int) * 2695360683038125 := rfl
  have hBridge12 : (q11EdgeS004G016082X + frequencyEdge 3) = q11EdgeS004G016082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G016082F03LogArgument_exact : q11EdgeS004G016082F03U ^ 2 + q11EdgeS004G016082Y ^ 2 = q11EdgeS004G016082F03LogArgument := by
  have hBridge1 : q11EdgeS004G016082F03U = N3.frac (15124328609351658) (2695360683038125) := rfl
  have hInt2 : (2695360683038125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2695360683038125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (7264969211667747741080203515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15124328609351658 : Int) * (15124328609351658 : Int) * (7264969211667747741080203515625 : Int) = (228745315883653057181091107348964 : Int) * 2695360683038125 * 2695360683038125 := rfl
  have hBridge6 : (q11EdgeS004G016082F03U * q11EdgeS004G016082F03U) = N3.frac (228745315883653057181091107348964) (7264969211667747741080203515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F03U ^ 2) = (q11EdgeS004G016082F03U * q11EdgeS004G016082F03U) := pow_two q11EdgeS004G016082F03U
  have hBridge8 : (q11EdgeS004G016082F03U ^ 2) = N3.frac (228745315883653057181091107348964) (7264969211667747741080203515625) := hBridge7.trans hBridge6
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
  have hInt20 : ((228745315883653057181091107348964 : Int) * 74393284727477736868661284 + (39839654571659967041015625 : Int) * 7264969211667747741080203515625) * (29059876846670990964320814062500 : Int) = (930543628601666903349761157911481 : Int) * 7264969211667747741080203515625 * 74393284727477736868661284 := rfl
  have hBridge21 : ((q11EdgeS004G016082F03U ^ 2) + (q11EdgeS004G016082Y ^ 2)) = N3.frac (930543628601666903349761157911481) (29059876846670990964320814062500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G016082F03LogArgument = N3.frac (930543628601666903349761157911481) (29059876846670990964320814062500) := rfl
  have hInt23 : (29059876846670990964320814062500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (29059876846670990964320814062500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (930543628601666903349761157911481 : Int) * 29059876846670990964320814062500 = (930543628601666903349761157911481 : Int) * 29059876846670990964320814062500 := rfl
  have hBridge26 : ((q11EdgeS004G016082F03U ^ 2) + (q11EdgeS004G016082Y ^ 2)) = q11EdgeS004G016082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G016082F03AtanArgument_exact : q11EdgeS004G016082F03U / q11EdgeS004G016082Y = q11EdgeS004G016082F03AtanArgument := by
  have hBridge1 : q11EdgeS004G016082F03U = N3.frac (15124328609351658) (2695360683038125) := rfl
  have hBridge2 : q11EdgeS004G016082Y = N3.frac (6311866171875) (8625154185722) := rfl
  have hInt3 : (2695360683038125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (8625154185722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1314972119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6311866171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (15124328609351658 : Int) * 8625154185722 * (1314972119140625 : Int) = (10082885739567772 : Int) * 2695360683038125 * (6311866171875 : Int) := rfl
  have hBridge8 : (q11EdgeS004G016082F03U / q11EdgeS004G016082Y) = N3.frac (10082885739567772) (1314972119140625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G016082F03AtanArgument = N3.frac (10082885739567772) (1314972119140625) := rfl
  have hInt10 : (1314972119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1314972119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10082885739567772 : Int) * 1314972119140625 = (10082885739567772 : Int) * 1314972119140625 := rfl
  have hBridge13 : (q11EdgeS004G016082F03U / q11EdgeS004G016082Y) = q11EdgeS004G016082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G016082F03LogK : Int := 5
def q11EdgeS004G016082F03LogDown : Rat := ((275063412927 : Rat) / 274877906944)
def q11EdgeS004G016082F03LogUp : Rat := ((1100253651709 : Rat) / 1099511627776)
def q11EdgeS004G016082F03LogY : Rat := ((185505983 : Rat) / 549941319871)
theorem q11EdgeS004G016082F03LogK_exact : logRed q11EdgeS004G016082F03LogArgument = q11EdgeS004G016082F03LogK := by
  have hBridge1 : q11EdgeS004G016082F03LogArgument = N3.frac (930543628601666903349761157911481) (29059876846670990964320814062500) := rfl
  have hInt2 : (29059876846670990964320814062500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2070717120407000551006149678079 : Int) * 930543628601666903349761157911481 + (66307666518960623463767302905922 : Int) * 29059876846670990964320814062500 = 1 := rfl
  have hBridge4 : q11EdgeS004G016082F03LogArgument.num = (930543628601666903349761157911481 : Int) ∧ q11EdgeS004G016082F03LogArgument.den = (29059876846670990964320814062500 : Nat) := N3.canonical hInt2 (-2070717120407000551006149678079) (66307666518960623463767302905922) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 109 ≤ 930543628601666903349761157911481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (930543628601666903349761157911481 : Nat) < 2 ^ (109 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 930543628601666903349761157911481 = 109 := N3.log2 hInt5 hInt6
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
  have hInt21 : (930543628601666903349761157911481 : Int) * 1 * (929916059093471710858266050000000 : Int) = (930543628601666903349761157911481 : Int) * 29059876846670990964320814062500 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G016082F03LogArgument / pow2z (5 : Int)) = N3.frac (930543628601666903349761157911481) (929916059093471710858266050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (929916059093471710858266050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 929916059093471710858266049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (930543628601666903349761157911481 : Int) * 3 ≤ (4 : Int) * 929916059093471710858266050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 928033350568886133383780726265557 rfl
  have hBridge42 : (q11EdgeS004G016082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (929916059093471710858266050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 929916059093471710858266049999999 rfl
  have hInt45 : (2 : Int) * 929916059093471710858266050000000 ≤ (930543628601666903349761157911481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 931798767618057288332751373734443 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G016082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (109 : Int) - 104 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G016082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G016082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 930543628601666903349761157911481 : Int) - (Nat.log2 29059876846670990964320814062500 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G016082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS004G016082F03LogDown_exact : rdn (q11EdgeS004G016082F03LogArgument / pow2z q11EdgeS004G016082F03LogK) = q11EdgeS004G016082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G016082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G016082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G016082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082F03LogArgument = N3.frac (930543628601666903349761157911481) (29059876846670990964320814062500) := rfl
  have hInt10 : (29059876846670990964320814062500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (929916059093471710858266050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (930543628601666903349761157911481 : Int) * 1 * (929916059093471710858266050000000 : Int) = (930543628601666903349761157911481 : Int) * 29059876846670990964320814062500 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082F03LogArgument / pow2z q11EdgeS004G016082F03LogK) = N3.frac (930543628601666903349761157911481) (929916059093471710858266050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (929916059093471710858266050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1100253651708 : Int) * 929916059093471710858266050000000 ≤ (930543628601666903349761157911481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 899797633839621466570141428896256 rfl
  have hInt18 : (930543628601666903349761157911481 : Int) * 1099511627776 < ((1100253651708 : Int)+1) * 929916059093471710858266050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30118425253850244288124621103743 rfl
  have hBridge19 : (rdn (q11EdgeS004G016082F03LogArgument / pow2z q11EdgeS004G016082F03LogK)) = N3.frac (1100253651708) 1099511627776 := root129_rdn_cert (1100253651708 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G016082F03LogDown = N3.frac (275063412927) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1100253651708 : Int) * 274877906944 = (275063412927 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G016082F03LogArgument / pow2z q11EdgeS004G016082F03LogK)) = q11EdgeS004G016082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G016082F03LogUp_exact : rup (q11EdgeS004G016082F03LogArgument / pow2z q11EdgeS004G016082F03LogK) = q11EdgeS004G016082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G016082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G016082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G016082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082F03LogArgument = N3.frac (930543628601666903349761157911481) (29059876846670990964320814062500) := rfl
  have hInt10 : (29059876846670990964320814062500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (929916059093471710858266050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (930543628601666903349761157911481 : Int) * 1 * (929916059093471710858266050000000 : Int) = (930543628601666903349761157911481 : Int) * 29059876846670990964320814062500 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082F03LogArgument / pow2z q11EdgeS004G016082F03LogK) = N3.frac (930543628601666903349761157911481) (929916059093471710858266050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (929916059093471710858266050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1100253651709 : Int)-1) * 929916059093471710858266050000000 < (930543628601666903349761157911481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 899797633839621466570141428896255 rfl
  have hInt18 : (930543628601666903349761157911481 : Int) * 1099511627776 ≤ (1100253651709 : Int) * 929916059093471710858266050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30118425253850244288124621103744 rfl
  have hBridge19 : (rup (q11EdgeS004G016082F03LogArgument / pow2z q11EdgeS004G016082F03LogK)) = N3.frac (1100253651709) 1099511627776 := root129_rup_cert (1100253651709 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G016082F03LogUp = N3.frac (1100253651709) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1100253651709 : Int) * 1099511627776 = (1100253651709 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G016082F03LogArgument / pow2z q11EdgeS004G016082F03LogK)) = q11EdgeS004G016082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G016082F03LogY_exact : logCoordinate q11EdgeS004G016082F03LogDown = q11EdgeS004G016082F03LogY := by
  have hBridge1 : q11EdgeS004G016082F03LogDown = N3.frac (275063412927) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((275063412927 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (185505983 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS004G016082F03LogDown - (1 : Rat)) = N3.frac (185505983) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((275063412927 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (549941319871 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS004G016082F03LogDown + (1 : Rat)) = N3.frac (549941319871) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (549941319871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (549941319871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (185505983 : Int) * 274877906944 * (549941319871 : Int) = (185505983 : Int) * 274877906944 * (549941319871 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G016082F03LogDown - (1 : Rat)) / (q11EdgeS004G016082F03LogDown + (1 : Rat))) = N3.frac (185505983) (549941319871) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G016082F03LogDown = ((q11EdgeS004G016082F03LogDown - (1 : Rat)) / (q11EdgeS004G016082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G016082F03LogDown = N3.frac (185505983) (549941319871) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G016082F03LogY = N3.frac (185505983) (549941319871) := rfl
  have hInt23 : (549941319871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (549941319871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (185505983 : Int) * 549941319871 = (185505983 : Int) * 549941319871 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G016082F03LogDown = q11EdgeS004G016082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G016082F03LogH0 : Rat := ((8767318256942528693432227813636749918539039708197278120216350508145406273336034220636391232433549459174250190372328042348 : Rat) / 8767317924414184782248702258378974752334562271836249500458212942857499611531953441697605770752677769685845440384888531465)
def q11EdgeS004G016082F03LogH1 : Rat := ((9663018857170964452217533238871887751279301960659895287546273705891079426682306959473555287947747 : Rat) / 28989054592409529873561571755585475370044909829090936462627607468715932374146065896854565030057865)
def q11EdgeS004G016082F03LogH2 : Rat := ((19170409051140950321528540106530595875692615293113291993783938422402111328 : Rat) / 95852037465363346725824091195239834162926770871098409961941634777664128265)
def q11EdgeS004G016082F03LogH3 : Rat := ((9055254059098090001929877377125250197823436895215 : Rat) / 63386772804016145466704564748833649881672668996533)
def q11EdgeS004G016082F03LogH4 : Rat := ((3326790318028260493189652 : Rat) / 29941110074844296406207459)
def q11EdgeS004G016082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G016082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G016082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G016082F03LogP1 : Rat := ((34412469728796289 : Rat) / 302435455301457539456641)
def q11EdgeS004G016082F03LogP2 : Rat := ((1184218072835320936199112860171521 : Rat) / 91467204623399921308375995308562265341519002881)
def q11EdgeS004G016082F03LogP3 : Rat := ((40751868583738960671116555554073018680529408285569 : Rat) / 27662925675429537294610127329073545212965879039278040393056748853582721)
def q11EdgeS004G016082F03LogP4 : Rat := ((1402372444029801481831657945218010753350894015612995673749539453441 : Rat) / 8366249521618911940421810030471998663793624770300414563528891044362462445641000258832486300161)
def q11EdgeS004G016082F03LogP5 : Rat := ((48259099278673611574465517624031726483605819438793603031099447407534424955889080449 : Rat) / 2530250483236416964573940045708217821741576413228354834187074442383116771004892768166697192136414940746275740370819201)
def q11EdgeS004G016082F03LogP6 : Rat := ((1660714793066330484204240774503861845491983749172022807502856295833337625789118895990669107853653761 : Rat) / 765237456924338722136065563100356482990277967982388127028979502346806911805627088947734937429874390521460515929078336842081659106077589763841)
theorem q11EdgeS004G016082F03LogH6_exact : hsum (q11EdgeS004G016082F03LogY ^ 2) 6 0 = q11EdgeS004G016082F03LogH6 := by
  have hBridge1 : q11EdgeS004G016082F03LogY = N3.frac (185505983) (549941319871) := rfl
  have hInt2 : (549941319871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549941319871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (302435455301457539456641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (185505983 : Int) * (185505983 : Int) * (302435455301457539456641 : Int) = (34412469728796289 : Int) * 549941319871 * 549941319871 := rfl
  have hBridge6 : (q11EdgeS004G016082F03LogY * q11EdgeS004G016082F03LogY) = N3.frac (34412469728796289) (302435455301457539456641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F03LogY ^ 2) = (q11EdgeS004G016082F03LogY * q11EdgeS004G016082F03LogY) := pow_two q11EdgeS004G016082F03LogY
  have hBridge8 : (q11EdgeS004G016082F03LogY ^ 2) = N3.frac (34412469728796289) (302435455301457539456641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G016082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G016082F03LogH5_exact : hsum (q11EdgeS004G016082F03LogY ^ 2) 5 1 = q11EdgeS004G016082F03LogH5 := by
  have hBridge1 : q11EdgeS004G016082F03LogY = N3.frac (185505983) (549941319871) := rfl
  have hInt2 : (549941319871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549941319871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (302435455301457539456641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (185505983 : Int) * (185505983 : Int) * (302435455301457539456641 : Int) = (34412469728796289 : Int) * 549941319871 * 549941319871 := rfl
  have hBridge6 : (q11EdgeS004G016082F03LogY * q11EdgeS004G016082F03LogY) = N3.frac (34412469728796289) (302435455301457539456641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F03LogY ^ 2) = (q11EdgeS004G016082F03LogY * q11EdgeS004G016082F03LogY) := pow_two q11EdgeS004G016082F03LogY
  have hBridge8 : (q11EdgeS004G016082F03LogY ^ 2) = N3.frac (34412469728796289) (302435455301457539456641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (302435455301457539456641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34412469728796289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 302435455301457539456641 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G016082F03LogY ^ 2) * q11EdgeS004G016082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G016082F03LogY ^ 2) * q11EdgeS004G016082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G016082F03LogY ^ 2) * q11EdgeS004G016082F03LogH6)) = q11EdgeS004G016082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082F03LogY ^ 2) 5 0 q11EdgeS004G016082F03LogH6 q11EdgeS004G016082F03LogH5 q11EdgeS004G016082F03LogH6_exact hBridge32
theorem q11EdgeS004G016082F03LogH4_exact : hsum (q11EdgeS004G016082F03LogY ^ 2) 4 2 = q11EdgeS004G016082F03LogH4 := by
  have hBridge1 : q11EdgeS004G016082F03LogY = N3.frac (185505983) (549941319871) := rfl
  have hInt2 : (549941319871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549941319871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (302435455301457539456641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (185505983 : Int) * (185505983 : Int) * (302435455301457539456641 : Int) = (34412469728796289 : Int) * 549941319871 * 549941319871 := rfl
  have hBridge6 : (q11EdgeS004G016082F03LogY * q11EdgeS004G016082F03LogY) = N3.frac (34412469728796289) (302435455301457539456641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F03LogY ^ 2) = (q11EdgeS004G016082F03LogY * q11EdgeS004G016082F03LogY) := pow_two q11EdgeS004G016082F03LogY
  have hBridge8 : (q11EdgeS004G016082F03LogY ^ 2) = N3.frac (34412469728796289) (302435455301457539456641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082F03LogH4 = N3.frac (3326790318028260493189652) (29941110074844296406207459) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (302435455301457539456641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3326790008316032934023051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34412469728796289 : Int) * (1 : Int) * (3326790008316032934023051 : Int) = (34412469728796289 : Int) * 302435455301457539456641 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G016082F03LogY ^ 2) * q11EdgeS004G016082F03LogH5) = N3.frac (34412469728796289) (3326790008316032934023051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3326790008316032934023051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29941110074844296406207459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3326790008316032934023051 + (34412469728796289 : Int) * 9) * (29941110074844296406207459 : Int) = (3326790318028260493189652 : Int) * 9 * 3326790008316032934023051 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G016082F03LogY ^ 2) * q11EdgeS004G016082F03LogH5)) = N3.frac (3326790318028260493189652) (29941110074844296406207459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29941110074844296406207459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29941110074844296406207459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3326790318028260493189652 : Int) * 29941110074844296406207459 = (3326790318028260493189652 : Int) * 29941110074844296406207459 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G016082F03LogY ^ 2) * q11EdgeS004G016082F03LogH5)) = q11EdgeS004G016082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082F03LogY ^ 2) 4 1 q11EdgeS004G016082F03LogH5 q11EdgeS004G016082F03LogH4 q11EdgeS004G016082F03LogH5_exact hBridge32
theorem q11EdgeS004G016082F03LogH3_exact : hsum (q11EdgeS004G016082F03LogY ^ 2) 3 3 = q11EdgeS004G016082F03LogH3 := by
  have hBridge1 : q11EdgeS004G016082F03LogY = N3.frac (185505983) (549941319871) := rfl
  have hInt2 : (549941319871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549941319871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (302435455301457539456641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (185505983 : Int) * (185505983 : Int) * (302435455301457539456641 : Int) = (34412469728796289 : Int) * 549941319871 * 549941319871 := rfl
  have hBridge6 : (q11EdgeS004G016082F03LogY * q11EdgeS004G016082F03LogY) = N3.frac (34412469728796289) (302435455301457539456641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F03LogY ^ 2) = (q11EdgeS004G016082F03LogY * q11EdgeS004G016082F03LogY) := pow_two q11EdgeS004G016082F03LogY
  have hBridge8 : (q11EdgeS004G016082F03LogY ^ 2) = N3.frac (34412469728796289) (302435455301457539456641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082F03LogH3 = N3.frac (9055254059098090001929877377125250197823436895215) (63386772804016145466704564748833649881672668996533) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082F03LogH4 = N3.frac (3326790318028260493189652) (29941110074844296406207459) := rfl
  have hInt19 : (302435455301457539456641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29941110074844296406207459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9055253257716592209529223535547664268810381285219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34412469728796289 : Int) * (3326790318028260493189652 : Int) * (9055253257716592209529223535547664268810381285219 : Int) = (114483071113200093405939655132716150801428 : Int) * 302435455301457539456641 * 29941110074844296406207459 := rfl
  have hBridge23 : ((q11EdgeS004G016082F03LogY ^ 2) * q11EdgeS004G016082F03LogH4) = N3.frac (114483071113200093405939655132716150801428) (9055253257716592209529223535547664268810381285219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9055253257716592209529223535547664268810381285219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (63386772804016145466704564748833649881672668996533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9055253257716592209529223535547664268810381285219 + (114483071113200093405939655132716150801428 : Int) * 7) * (63386772804016145466704564748833649881672668996533 : Int) = (9055254059098090001929877377125250197823436895215 : Int) * 7 * 9055253257716592209529223535547664268810381285219 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G016082F03LogY ^ 2) * q11EdgeS004G016082F03LogH4)) = N3.frac (9055254059098090001929877377125250197823436895215) (63386772804016145466704564748833649881672668996533) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (63386772804016145466704564748833649881672668996533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (63386772804016145466704564748833649881672668996533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9055254059098090001929877377125250197823436895215 : Int) * 63386772804016145466704564748833649881672668996533 = (9055254059098090001929877377125250197823436895215 : Int) * 63386772804016145466704564748833649881672668996533 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G016082F03LogY ^ 2) * q11EdgeS004G016082F03LogH4)) = q11EdgeS004G016082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082F03LogY ^ 2) 3 2 q11EdgeS004G016082F03LogH4 q11EdgeS004G016082F03LogH3 q11EdgeS004G016082F03LogH4_exact hBridge32
theorem q11EdgeS004G016082F03LogH2_exact : hsum (q11EdgeS004G016082F03LogY ^ 2) 2 4 = q11EdgeS004G016082F03LogH2 := by
  have hBridge1 : q11EdgeS004G016082F03LogY = N3.frac (185505983) (549941319871) := rfl
  have hInt2 : (549941319871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549941319871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (302435455301457539456641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (185505983 : Int) * (185505983 : Int) * (302435455301457539456641 : Int) = (34412469728796289 : Int) * 549941319871 * 549941319871 := rfl
  have hBridge6 : (q11EdgeS004G016082F03LogY * q11EdgeS004G016082F03LogY) = N3.frac (34412469728796289) (302435455301457539456641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F03LogY ^ 2) = (q11EdgeS004G016082F03LogY * q11EdgeS004G016082F03LogY) := pow_two q11EdgeS004G016082F03LogY
  have hBridge8 : (q11EdgeS004G016082F03LogY ^ 2) = N3.frac (34412469728796289) (302435455301457539456641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082F03LogH2 = N3.frac (19170409051140950321528540106530595875692615293113291993783938422402111328) (95852037465363346725824091195239834162926770871098409961941634777664128265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082F03LogH3 = N3.frac (9055254059098090001929877377125250197823436895215) (63386772804016145466704564748833649881672668996533) := rfl
  have hInt19 : (302435455301457539456641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (63386772804016145466704564748833649881672668996533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19170407493072669345164818239047966832585354174219681992388326955532825653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34412469728796289 : Int) * (9055254059098090001929877377125250197823436895215 : Int) * (19170407493072669345164818239047966832585354174219681992388326955532825653 : Int) = (311613656195272744373496525808621452223778722000279122293373857135 : Int) * 302435455301457539456641 * 63386772804016145466704564748833649881672668996533 := rfl
  have hBridge23 : ((q11EdgeS004G016082F03LogY ^ 2) * q11EdgeS004G016082F03LogH3) = N3.frac (311613656195272744373496525808621452223778722000279122293373857135) (19170407493072669345164818239047966832585354174219681992388326955532825653) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19170407493072669345164818239047966832585354174219681992388326955532825653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (95852037465363346725824091195239834162926770871098409961941634777664128265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19170407493072669345164818239047966832585354174219681992388326955532825653 + (311613656195272744373496525808621452223778722000279122293373857135 : Int) * 5) * (95852037465363346725824091195239834162926770871098409961941634777664128265 : Int) = (19170409051140950321528540106530595875692615293113291993783938422402111328 : Int) * 5 * 19170407493072669345164818239047966832585354174219681992388326955532825653 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G016082F03LogY ^ 2) * q11EdgeS004G016082F03LogH3)) = N3.frac (19170409051140950321528540106530595875692615293113291993783938422402111328) (95852037465363346725824091195239834162926770871098409961941634777664128265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (95852037465363346725824091195239834162926770871098409961941634777664128265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (95852037465363346725824091195239834162926770871098409961941634777664128265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19170409051140950321528540106530595875692615293113291993783938422402111328 : Int) * 95852037465363346725824091195239834162926770871098409961941634777664128265 = (19170409051140950321528540106530595875692615293113291993783938422402111328 : Int) * 95852037465363346725824091195239834162926770871098409961941634777664128265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G016082F03LogY ^ 2) * q11EdgeS004G016082F03LogH3)) = q11EdgeS004G016082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082F03LogY ^ 2) 2 3 q11EdgeS004G016082F03LogH3 q11EdgeS004G016082F03LogH2 q11EdgeS004G016082F03LogH3_exact hBridge32
theorem q11EdgeS004G016082F03LogH1_exact : hsum (q11EdgeS004G016082F03LogY ^ 2) 1 5 = q11EdgeS004G016082F03LogH1 := by
  have hBridge1 : q11EdgeS004G016082F03LogY = N3.frac (185505983) (549941319871) := rfl
  have hInt2 : (549941319871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549941319871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (302435455301457539456641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (185505983 : Int) * (185505983 : Int) * (302435455301457539456641 : Int) = (34412469728796289 : Int) * 549941319871 * 549941319871 := rfl
  have hBridge6 : (q11EdgeS004G016082F03LogY * q11EdgeS004G016082F03LogY) = N3.frac (34412469728796289) (302435455301457539456641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F03LogY ^ 2) = (q11EdgeS004G016082F03LogY * q11EdgeS004G016082F03LogY) := pow_two q11EdgeS004G016082F03LogY
  have hBridge8 : (q11EdgeS004G016082F03LogY ^ 2) = N3.frac (34412469728796289) (302435455301457539456641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082F03LogH1 = N3.frac (9663018857170964452217533238871887751279301960659895287546273705891079426682306959473555287947747) (28989054592409529873561571755585475370044909829090936462627607468715932374146065896854565030057865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082F03LogH2 = N3.frac (19170409051140950321528540106530595875692615293113291993783938422402111328) (95852037465363346725824091195239834162926770871098409961941634777664128265) := rfl
  have hInt19 : (302435455301457539456641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (95852037465363346725824091195239834162926770871098409961941634777664128265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (28989054592409529873561571755585475370044909829090936462627607468715932374146065896854565030057865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34412469728796289 : Int) * (19170409051140950321528540106530595875692615293113291993783938422402111328 : Int) * (28989054592409529873561571755585475370044909829090936462627607468715932374146065896854565030057865 : Int) = (659701121161030342653676729294597665350962916466670404549652435301966951660522033611261792 : Int) * 302435455301457539456641 * 95852037465363346725824091195239834162926770871098409961941634777664128265 := rfl
  have hBridge23 : ((q11EdgeS004G016082F03LogY ^ 2) * q11EdgeS004G016082F03LogH2) = N3.frac (659701121161030342653676729294597665350962916466670404549652435301966951660522033611261792) (28989054592409529873561571755585475370044909829090936462627607468715932374146065896854565030057865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28989054592409529873561571755585475370044909829090936462627607468715932374146065896854565030057865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (28989054592409529873561571755585475370044909829090936462627607468715932374146065896854565030057865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 28989054592409529873561571755585475370044909829090936462627607468715932374146065896854565030057865 + (659701121161030342653676729294597665350962916466670404549652435301966951660522033611261792 : Int) * 3) * (28989054592409529873561571755585475370044909829090936462627607468715932374146065896854565030057865 : Int) = (9663018857170964452217533238871887751279301960659895287546273705891079426682306959473555287947747 : Int) * 3 * 28989054592409529873561571755585475370044909829090936462627607468715932374146065896854565030057865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G016082F03LogY ^ 2) * q11EdgeS004G016082F03LogH2)) = N3.frac (9663018857170964452217533238871887751279301960659895287546273705891079426682306959473555287947747) (28989054592409529873561571755585475370044909829090936462627607468715932374146065896854565030057865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (28989054592409529873561571755585475370044909829090936462627607468715932374146065896854565030057865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28989054592409529873561571755585475370044909829090936462627607468715932374146065896854565030057865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9663018857170964452217533238871887751279301960659895287546273705891079426682306959473555287947747 : Int) * 28989054592409529873561571755585475370044909829090936462627607468715932374146065896854565030057865 = (9663018857170964452217533238871887751279301960659895287546273705891079426682306959473555287947747 : Int) * 28989054592409529873561571755585475370044909829090936462627607468715932374146065896854565030057865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G016082F03LogY ^ 2) * q11EdgeS004G016082F03LogH2)) = q11EdgeS004G016082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082F03LogY ^ 2) 1 4 q11EdgeS004G016082F03LogH2 q11EdgeS004G016082F03LogH1 q11EdgeS004G016082F03LogH2_exact hBridge32
theorem q11EdgeS004G016082F03LogH0_exact : hsum (q11EdgeS004G016082F03LogY ^ 2) 0 6 = q11EdgeS004G016082F03LogH0 := by
  have hBridge1 : q11EdgeS004G016082F03LogY = N3.frac (185505983) (549941319871) := rfl
  have hInt2 : (549941319871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549941319871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (302435455301457539456641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (185505983 : Int) * (185505983 : Int) * (302435455301457539456641 : Int) = (34412469728796289 : Int) * 549941319871 * 549941319871 := rfl
  have hBridge6 : (q11EdgeS004G016082F03LogY * q11EdgeS004G016082F03LogY) = N3.frac (34412469728796289) (302435455301457539456641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F03LogY ^ 2) = (q11EdgeS004G016082F03LogY * q11EdgeS004G016082F03LogY) := pow_two q11EdgeS004G016082F03LogY
  have hBridge8 : (q11EdgeS004G016082F03LogY ^ 2) = N3.frac (34412469728796289) (302435455301457539456641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082F03LogH0 = N3.frac (8767318256942528693432227813636749918539039708197278120216350508145406273336034220636391232433549459174250190372328042348) (8767317924414184782248702258378974752334562271836249500458212942857499611531953441697605770752677769685845440384888531465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082F03LogH1 = N3.frac (9663018857170964452217533238871887751279301960659895287546273705891079426682306959473555287947747) (28989054592409529873561571755585475370044909829090936462627607468715932374146065896854565030057865) := rfl
  have hInt19 : (302435455301457539456641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (28989054592409529873561571755585475370044909829090936462627607468715932374146065896854565030057865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8767317924414184782248702258378974752334562271836249500458212942857499611531953441697605770752677769685845440384888531465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34412469728796289 : Int) * (9663018857170964452217533238871887751279301960659895287546273705891079426682306959473555287947747 : Int) * (8767317924414184782248702258378974752334562271836249500458212942857499611531953441697605770752677769685845440384888531465 : Int) = (332528343911183525555257775166204477436361028619758137565287906661804080778938785461680871689488404749987439510883 : Int) * 302435455301457539456641 * 28989054592409529873561571755585475370044909829090936462627607468715932374146065896854565030057865 := rfl
  have hBridge23 : ((q11EdgeS004G016082F03LogY ^ 2) * q11EdgeS004G016082F03LogH1) = N3.frac (332528343911183525555257775166204477436361028619758137565287906661804080778938785461680871689488404749987439510883) (8767317924414184782248702258378974752334562271836249500458212942857499611531953441697605770752677769685845440384888531465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8767317924414184782248702258378974752334562271836249500458212942857499611531953441697605770752677769685845440384888531465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8767317924414184782248702258378974752334562271836249500458212942857499611531953441697605770752677769685845440384888531465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8767317924414184782248702258378974752334562271836249500458212942857499611531953441697605770752677769685845440384888531465 + (332528343911183525555257775166204477436361028619758137565287906661804080778938785461680871689488404749987439510883 : Int) * 1) * (8767317924414184782248702258378974752334562271836249500458212942857499611531953441697605770752677769685845440384888531465 : Int) = (8767318256942528693432227813636749918539039708197278120216350508145406273336034220636391232433549459174250190372328042348 : Int) * 1 * 8767317924414184782248702258378974752334562271836249500458212942857499611531953441697605770752677769685845440384888531465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G016082F03LogY ^ 2) * q11EdgeS004G016082F03LogH1)) = N3.frac (8767318256942528693432227813636749918539039708197278120216350508145406273336034220636391232433549459174250190372328042348) (8767317924414184782248702258378974752334562271836249500458212942857499611531953441697605770752677769685845440384888531465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8767317924414184782248702258378974752334562271836249500458212942857499611531953441697605770752677769685845440384888531465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8767317924414184782248702258378974752334562271836249500458212942857499611531953441697605770752677769685845440384888531465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8767318256942528693432227813636749918539039708197278120216350508145406273336034220636391232433549459174250190372328042348 : Int) * 8767317924414184782248702258378974752334562271836249500458212942857499611531953441697605770752677769685845440384888531465 = (8767318256942528693432227813636749918539039708197278120216350508145406273336034220636391232433549459174250190372328042348 : Int) * 8767317924414184782248702258378974752334562271836249500458212942857499611531953441697605770752677769685845440384888531465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G016082F03LogY ^ 2) * q11EdgeS004G016082F03LogH1)) = q11EdgeS004G016082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082F03LogY ^ 2) 0 5 q11EdgeS004G016082F03LogH1 q11EdgeS004G016082F03LogH0 q11EdgeS004G016082F03LogH1_exact hBridge32
theorem q11EdgeS004G016082F03LogP0_exact : (q11EdgeS004G016082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G016082F03LogP0 := by
  have hBridge1 : q11EdgeS004G016082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G016082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G016082F03LogP1_exact : (q11EdgeS004G016082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G016082F03LogP1 := by
  have hBridge1 : q11EdgeS004G016082F03LogP1 = N3.frac (34412469728796289) (302435455301457539456641) := rfl
  have hBridge2 : q11EdgeS004G016082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G016082F03LogY = N3.frac (185505983) (549941319871) := rfl
  have hInt4 : (549941319871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549941319871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (302435455301457539456641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (185505983 : Int) * (185505983 : Int) * (302435455301457539456641 : Int) = (34412469728796289 : Int) * 549941319871 * 549941319871 := rfl
  have hBridge8 : (q11EdgeS004G016082F03LogY * q11EdgeS004G016082F03LogY) = N3.frac (34412469728796289) (302435455301457539456641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082F03LogY ^ 2) = (q11EdgeS004G016082F03LogY * q11EdgeS004G016082F03LogY) := pow_two q11EdgeS004G016082F03LogY
  have hBridge10 : (q11EdgeS004G016082F03LogY ^ 2) = N3.frac (34412469728796289) (302435455301457539456641) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (302435455301457539456641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (302435455301457539456641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (34412469728796289 : Int) * (302435455301457539456641 : Int) = (34412469728796289 : Int) * 1 * 302435455301457539456641 := rfl
  have hBridge15 : (q11EdgeS004G016082F03LogP0 * (q11EdgeS004G016082F03LogY ^ 2)) = N3.frac (34412469728796289) (302435455301457539456641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (302435455301457539456641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (302435455301457539456641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34412469728796289 : Int) * 302435455301457539456641 = (34412469728796289 : Int) * 302435455301457539456641 := rfl
  have hBridge19 : (q11EdgeS004G016082F03LogP0 * (q11EdgeS004G016082F03LogY ^ 2)) = q11EdgeS004G016082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082F03LogY ^ 2) 0 q11EdgeS004G016082F03LogP0 q11EdgeS004G016082F03LogP1 q11EdgeS004G016082F03LogP0_exact hBridge19
theorem q11EdgeS004G016082F03LogP2_exact : (q11EdgeS004G016082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G016082F03LogP2 := by
  have hBridge1 : q11EdgeS004G016082F03LogP2 = N3.frac (1184218072835320936199112860171521) (91467204623399921308375995308562265341519002881) := rfl
  have hBridge2 : q11EdgeS004G016082F03LogP1 = N3.frac (34412469728796289) (302435455301457539456641) := rfl
  have hBridge3 : q11EdgeS004G016082F03LogY = N3.frac (185505983) (549941319871) := rfl
  have hInt4 : (549941319871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549941319871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (302435455301457539456641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (185505983 : Int) * (185505983 : Int) * (302435455301457539456641 : Int) = (34412469728796289 : Int) * 549941319871 * 549941319871 := rfl
  have hBridge8 : (q11EdgeS004G016082F03LogY * q11EdgeS004G016082F03LogY) = N3.frac (34412469728796289) (302435455301457539456641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082F03LogY ^ 2) = (q11EdgeS004G016082F03LogY * q11EdgeS004G016082F03LogY) := pow_two q11EdgeS004G016082F03LogY
  have hBridge10 : (q11EdgeS004G016082F03LogY ^ 2) = N3.frac (34412469728796289) (302435455301457539456641) := hBridge9.trans hBridge8
  have hInt11 : (302435455301457539456641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (302435455301457539456641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (91467204623399921308375995308562265341519002881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34412469728796289 : Int) * (34412469728796289 : Int) * (91467204623399921308375995308562265341519002881 : Int) = (1184218072835320936199112860171521 : Int) * 302435455301457539456641 * 302435455301457539456641 := rfl
  have hBridge15 : (q11EdgeS004G016082F03LogP1 * (q11EdgeS004G016082F03LogY ^ 2)) = N3.frac (1184218072835320936199112860171521) (91467204623399921308375995308562265341519002881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (91467204623399921308375995308562265341519002881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (91467204623399921308375995308562265341519002881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1184218072835320936199112860171521 : Int) * 91467204623399921308375995308562265341519002881 = (1184218072835320936199112860171521 : Int) * 91467204623399921308375995308562265341519002881 := rfl
  have hBridge19 : (q11EdgeS004G016082F03LogP1 * (q11EdgeS004G016082F03LogY ^ 2)) = q11EdgeS004G016082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082F03LogY ^ 2) 1 q11EdgeS004G016082F03LogP1 q11EdgeS004G016082F03LogP2 q11EdgeS004G016082F03LogP1_exact hBridge19
theorem q11EdgeS004G016082F03LogP3_exact : (q11EdgeS004G016082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G016082F03LogP3 := by
  have hBridge1 : q11EdgeS004G016082F03LogP3 = N3.frac (40751868583738960671116555554073018680529408285569) (27662925675429537294610127329073545212965879039278040393056748853582721) := rfl
  have hBridge2 : q11EdgeS004G016082F03LogP2 = N3.frac (1184218072835320936199112860171521) (91467204623399921308375995308562265341519002881) := rfl
  have hBridge3 : q11EdgeS004G016082F03LogY = N3.frac (185505983) (549941319871) := rfl
  have hInt4 : (549941319871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549941319871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (302435455301457539456641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (185505983 : Int) * (185505983 : Int) * (302435455301457539456641 : Int) = (34412469728796289 : Int) * 549941319871 * 549941319871 := rfl
  have hBridge8 : (q11EdgeS004G016082F03LogY * q11EdgeS004G016082F03LogY) = N3.frac (34412469728796289) (302435455301457539456641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082F03LogY ^ 2) = (q11EdgeS004G016082F03LogY * q11EdgeS004G016082F03LogY) := pow_two q11EdgeS004G016082F03LogY
  have hBridge10 : (q11EdgeS004G016082F03LogY ^ 2) = N3.frac (34412469728796289) (302435455301457539456641) := hBridge9.trans hBridge8
  have hInt11 : (91467204623399921308375995308562265341519002881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (302435455301457539456641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27662925675429537294610127329073545212965879039278040393056748853582721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1184218072835320936199112860171521 : Int) * (34412469728796289 : Int) * (27662925675429537294610127329073545212965879039278040393056748853582721 : Int) = (40751868583738960671116555554073018680529408285569 : Int) * 91467204623399921308375995308562265341519002881 * 302435455301457539456641 := rfl
  have hBridge15 : (q11EdgeS004G016082F03LogP2 * (q11EdgeS004G016082F03LogY ^ 2)) = N3.frac (40751868583738960671116555554073018680529408285569) (27662925675429537294610127329073545212965879039278040393056748853582721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27662925675429537294610127329073545212965879039278040393056748853582721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27662925675429537294610127329073545212965879039278040393056748853582721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40751868583738960671116555554073018680529408285569 : Int) * 27662925675429537294610127329073545212965879039278040393056748853582721 = (40751868583738960671116555554073018680529408285569 : Int) * 27662925675429537294610127329073545212965879039278040393056748853582721 := rfl
  have hBridge19 : (q11EdgeS004G016082F03LogP2 * (q11EdgeS004G016082F03LogY ^ 2)) = q11EdgeS004G016082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082F03LogY ^ 2) 2 q11EdgeS004G016082F03LogP2 q11EdgeS004G016082F03LogP3 q11EdgeS004G016082F03LogP2_exact hBridge19
theorem q11EdgeS004G016082F03LogP4_exact : (q11EdgeS004G016082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G016082F03LogP4 := by
  have hBridge1 : q11EdgeS004G016082F03LogP4 = N3.frac (1402372444029801481831657945218010753350894015612995673749539453441) (8366249521618911940421810030471998663793624770300414563528891044362462445641000258832486300161) := rfl
  have hBridge2 : q11EdgeS004G016082F03LogP3 = N3.frac (40751868583738960671116555554073018680529408285569) (27662925675429537294610127329073545212965879039278040393056748853582721) := rfl
  have hBridge3 : q11EdgeS004G016082F03LogY = N3.frac (185505983) (549941319871) := rfl
  have hInt4 : (549941319871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549941319871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (302435455301457539456641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (185505983 : Int) * (185505983 : Int) * (302435455301457539456641 : Int) = (34412469728796289 : Int) * 549941319871 * 549941319871 := rfl
  have hBridge8 : (q11EdgeS004G016082F03LogY * q11EdgeS004G016082F03LogY) = N3.frac (34412469728796289) (302435455301457539456641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082F03LogY ^ 2) = (q11EdgeS004G016082F03LogY * q11EdgeS004G016082F03LogY) := pow_two q11EdgeS004G016082F03LogY
  have hBridge10 : (q11EdgeS004G016082F03LogY ^ 2) = N3.frac (34412469728796289) (302435455301457539456641) := hBridge9.trans hBridge8
  have hInt11 : (27662925675429537294610127329073545212965879039278040393056748853582721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (302435455301457539456641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8366249521618911940421810030471998663793624770300414563528891044362462445641000258832486300161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40751868583738960671116555554073018680529408285569 : Int) * (34412469728796289 : Int) * (8366249521618911940421810030471998663793624770300414563528891044362462445641000258832486300161 : Int) = (1402372444029801481831657945218010753350894015612995673749539453441 : Int) * 27662925675429537294610127329073545212965879039278040393056748853582721 * 302435455301457539456641 := rfl
  have hBridge15 : (q11EdgeS004G016082F03LogP3 * (q11EdgeS004G016082F03LogY ^ 2)) = N3.frac (1402372444029801481831657945218010753350894015612995673749539453441) (8366249521618911940421810030471998663793624770300414563528891044362462445641000258832486300161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8366249521618911940421810030471998663793624770300414563528891044362462445641000258832486300161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8366249521618911940421810030471998663793624770300414563528891044362462445641000258832486300161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1402372444029801481831657945218010753350894015612995673749539453441 : Int) * 8366249521618911940421810030471998663793624770300414563528891044362462445641000258832486300161 = (1402372444029801481831657945218010753350894015612995673749539453441 : Int) * 8366249521618911940421810030471998663793624770300414563528891044362462445641000258832486300161 := rfl
  have hBridge19 : (q11EdgeS004G016082F03LogP3 * (q11EdgeS004G016082F03LogY ^ 2)) = q11EdgeS004G016082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082F03LogY ^ 2) 3 q11EdgeS004G016082F03LogP3 q11EdgeS004G016082F03LogP4 q11EdgeS004G016082F03LogP3_exact hBridge19
theorem q11EdgeS004G016082F03LogP5_exact : (q11EdgeS004G016082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G016082F03LogP5 := by
  have hBridge1 : q11EdgeS004G016082F03LogP5 = N3.frac (48259099278673611574465517624031726483605819438793603031099447407534424955889080449) (2530250483236416964573940045708217821741576413228354834187074442383116771004892768166697192136414940746275740370819201) := rfl
  have hBridge2 : q11EdgeS004G016082F03LogP4 = N3.frac (1402372444029801481831657945218010753350894015612995673749539453441) (8366249521618911940421810030471998663793624770300414563528891044362462445641000258832486300161) := rfl
  have hBridge3 : q11EdgeS004G016082F03LogY = N3.frac (185505983) (549941319871) := rfl
  have hInt4 : (549941319871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549941319871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (302435455301457539456641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (185505983 : Int) * (185505983 : Int) * (302435455301457539456641 : Int) = (34412469728796289 : Int) * 549941319871 * 549941319871 := rfl
  have hBridge8 : (q11EdgeS004G016082F03LogY * q11EdgeS004G016082F03LogY) = N3.frac (34412469728796289) (302435455301457539456641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082F03LogY ^ 2) = (q11EdgeS004G016082F03LogY * q11EdgeS004G016082F03LogY) := pow_two q11EdgeS004G016082F03LogY
  have hBridge10 : (q11EdgeS004G016082F03LogY ^ 2) = N3.frac (34412469728796289) (302435455301457539456641) := hBridge9.trans hBridge8
  have hInt11 : (8366249521618911940421810030471998663793624770300414563528891044362462445641000258832486300161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (302435455301457539456641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2530250483236416964573940045708217821741576413228354834187074442383116771004892768166697192136414940746275740370819201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1402372444029801481831657945218010753350894015612995673749539453441 : Int) * (34412469728796289 : Int) * (2530250483236416964573940045708217821741576413228354834187074442383116771004892768166697192136414940746275740370819201 : Int) = (48259099278673611574465517624031726483605819438793603031099447407534424955889080449 : Int) * 8366249521618911940421810030471998663793624770300414563528891044362462445641000258832486300161 * 302435455301457539456641 := rfl
  have hBridge15 : (q11EdgeS004G016082F03LogP4 * (q11EdgeS004G016082F03LogY ^ 2)) = N3.frac (48259099278673611574465517624031726483605819438793603031099447407534424955889080449) (2530250483236416964573940045708217821741576413228354834187074442383116771004892768166697192136414940746275740370819201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2530250483236416964573940045708217821741576413228354834187074442383116771004892768166697192136414940746275740370819201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2530250483236416964573940045708217821741576413228354834187074442383116771004892768166697192136414940746275740370819201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (48259099278673611574465517624031726483605819438793603031099447407534424955889080449 : Int) * 2530250483236416964573940045708217821741576413228354834187074442383116771004892768166697192136414940746275740370819201 = (48259099278673611574465517624031726483605819438793603031099447407534424955889080449 : Int) * 2530250483236416964573940045708217821741576413228354834187074442383116771004892768166697192136414940746275740370819201 := rfl
  have hBridge19 : (q11EdgeS004G016082F03LogP4 * (q11EdgeS004G016082F03LogY ^ 2)) = q11EdgeS004G016082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082F03LogY ^ 2) 4 q11EdgeS004G016082F03LogP4 q11EdgeS004G016082F03LogP5 q11EdgeS004G016082F03LogP4_exact hBridge19
theorem q11EdgeS004G016082F03LogP6_exact : (q11EdgeS004G016082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G016082F03LogP6 := by
  have hBridge1 : q11EdgeS004G016082F03LogP6 = N3.frac (1660714793066330484204240774503861845491983749172022807502856295833337625789118895990669107853653761) (765237456924338722136065563100356482990277967982388127028979502346806911805627088947734937429874390521460515929078336842081659106077589763841) := rfl
  have hBridge2 : q11EdgeS004G016082F03LogP5 = N3.frac (48259099278673611574465517624031726483605819438793603031099447407534424955889080449) (2530250483236416964573940045708217821741576413228354834187074442383116771004892768166697192136414940746275740370819201) := rfl
  have hBridge3 : q11EdgeS004G016082F03LogY = N3.frac (185505983) (549941319871) := rfl
  have hInt4 : (549941319871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549941319871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (302435455301457539456641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (185505983 : Int) * (185505983 : Int) * (302435455301457539456641 : Int) = (34412469728796289 : Int) * 549941319871 * 549941319871 := rfl
  have hBridge8 : (q11EdgeS004G016082F03LogY * q11EdgeS004G016082F03LogY) = N3.frac (34412469728796289) (302435455301457539456641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082F03LogY ^ 2) = (q11EdgeS004G016082F03LogY * q11EdgeS004G016082F03LogY) := pow_two q11EdgeS004G016082F03LogY
  have hBridge10 : (q11EdgeS004G016082F03LogY ^ 2) = N3.frac (34412469728796289) (302435455301457539456641) := hBridge9.trans hBridge8
  have hInt11 : (2530250483236416964573940045708217821741576413228354834187074442383116771004892768166697192136414940746275740370819201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (302435455301457539456641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (765237456924338722136065563100356482990277967982388127028979502346806911805627088947734937429874390521460515929078336842081659106077589763841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (48259099278673611574465517624031726483605819438793603031099447407534424955889080449 : Int) * (34412469728796289 : Int) * (765237456924338722136065563100356482990277967982388127028979502346806911805627088947734937429874390521460515929078336842081659106077589763841 : Int) = (1660714793066330484204240774503861845491983749172022807502856295833337625789118895990669107853653761 : Int) * 2530250483236416964573940045708217821741576413228354834187074442383116771004892768166697192136414940746275740370819201 * 302435455301457539456641 := rfl
  have hBridge15 : (q11EdgeS004G016082F03LogP5 * (q11EdgeS004G016082F03LogY ^ 2)) = N3.frac (1660714793066330484204240774503861845491983749172022807502856295833337625789118895990669107853653761) (765237456924338722136065563100356482990277967982388127028979502346806911805627088947734937429874390521460515929078336842081659106077589763841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (765237456924338722136065563100356482990277967982388127028979502346806911805627088947734937429874390521460515929078336842081659106077589763841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (765237456924338722136065563100356482990277967982388127028979502346806911805627088947734937429874390521460515929078336842081659106077589763841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1660714793066330484204240774503861845491983749172022807502856295833337625789118895990669107853653761 : Int) * 765237456924338722136065563100356482990277967982388127028979502346806911805627088947734937429874390521460515929078336842081659106077589763841 = (1660714793066330484204240774503861845491983749172022807502856295833337625789118895990669107853653761 : Int) * 765237456924338722136065563100356482990277967982388127028979502346806911805627088947734937429874390521460515929078336842081659106077589763841 := rfl
  have hBridge19 : (q11EdgeS004G016082F03LogP5 * (q11EdgeS004G016082F03LogY ^ 2)) = q11EdgeS004G016082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082F03LogY ^ 2) 5 q11EdgeS004G016082F03LogP5 q11EdgeS004G016082F03LogP6 q11EdgeS004G016082F03LogP5_exact hBridge19
def q11EdgeS004G016082F03LogPositive : QI := ⟨((3811358697589 : Rat) / 1099511627776), ((3811358697591 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G016082F03LogPositive_exact : logPos q11EdgeS004G016082F03LogArgument q11EdgeS004G016082F03LogK = q11EdgeS004G016082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G016082F03LogArgument q11EdgeS004G016082F03LogK q11EdgeS004G016082F03LogDown q11EdgeS004G016082F03LogUp q11EdgeS004G016082F03LogY q11EdgeS004G016082F03LogH0 q11EdgeS004G016082F03LogP6 q11EdgeS004G016082F03LogPositive
    q11EdgeS004G016082F03LogDown_exact q11EdgeS004G016082F03LogUp_exact q11EdgeS004G016082F03LogY_exact q11EdgeS004G016082F03LogH0_exact q11EdgeS004G016082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082F03LogDown = N3.frac (275063412927) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G016082F03LogUp = N3.frac (1100253651709) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G016082F03LogY = N3.frac (185505983) (549941319871) := rfl
  have hBridge7 : q11EdgeS004G016082F03LogH0 = N3.frac (8767318256942528693432227813636749918539039708197278120216350508145406273336034220636391232433549459174250190372328042348) (8767317924414184782248702258378974752334562271836249500458212942857499611531953441697605770752677769685845440384888531465) := rfl
  have hBridge8 : q11EdgeS004G016082F03LogP6 = N3.frac (1660714793066330484204240774503861845491983749172022807502856295833337625789118895990669107853653761) (765237456924338722136065563100356482990277967982388127028979502346806911805627088947734937429874390521460515929078336842081659106077589763841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (275063412927 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 275063412926 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G016082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (549941319871 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549941319870 rfl
  have hInt15 : (0 : Int) * 549941319871 ≤ (185505983 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 185505983 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G016082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (549941319871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8767317924414184782248702258378974752334562271836249500458212942857499611531953441697605770752677769685845440384888531465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4821510391081012993624334051349831844214654514344667341064454045077028438636752248018102364428353861768594394511772845237073013241015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (185505983 : Int) * (8767318256942528693432227813636749918539039708197278120216350508145406273336034220636391232433549459174250190372328042348 : Int) * (4821510391081012993624334051349831844214654514344667341064454045077028438636752248018102364428353861768594394511772845237073013241015 : Int) = (1626389991527970359780851064448626098563754484945169235615126273686063097669567717420792641145167074603237649852955849494231368084 : Int) * 549941319871 * 8767317924414184782248702258378974752334562271836249500458212942857499611531953441697605770752677769685845440384888531465 := rfl
  have hBridge21 : (q11EdgeS004G016082F03LogY * q11EdgeS004G016082F03LogH0) = N3.frac (1626389991527970359780851064448626098563754484945169235615126273686063097669567717420792641145167074603237649852955849494231368084) (4821510391081012993624334051349831844214654514344667341064454045077028438636752248018102364428353861768594394511772845237073013241015) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (4821510391081012993624334051349831844214654514344667341064454045077028438636752248018102364428353861768594394511772845237073013241015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4821510391081012993624334051349831844214654514344667341064454045077028438636752248018102364428353861768594394511772845237073013241015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1626389991527970359780851064448626098563754484945169235615126273686063097669567717420792641145167074603237649852955849494231368084 : Int) * (4821510391081012993624334051349831844214654514344667341064454045077028438636752248018102364428353861768594394511772845237073013241015 : Int) = (3252779983055940719561702128897252197127508969890338471230252547372126195339135434841585282290334149206475299705911698988462736168 : Int) * 1 * 4821510391081012993624334051349831844214654514344667341064454045077028438636752248018102364428353861768594394511772845237073013241015 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G016082F03LogY * q11EdgeS004G016082F03LogH0)) = N3.frac (3252779983055940719561702128897252197127508969890338471230252547372126195339135434841585282290334149206475299705911698988462736168) (4821510391081012993624334051349831844214654514344667341064454045077028438636752248018102364428353861768594394511772845237073013241015) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (549941319871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (765237456924338722136065563100356482990277967982388127028979502346806911805627088947734937429874390521460515929078336842081659106077589763841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (420835697075698345035381420222400879086285026573406405460916597386807735060772053100748868026044722829113688080649960391487913703957795712461198730584511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (185505983 : Int) * (1660714793066330484204240774503861845491983749172022807502856295833337625789118895990669107853653761 : Int) * (420835697075698345035381420222400879086285026573406405460916597386807735060772053100748868026044722829113688080649960391487913703957795712461198730584511 : Int) = (308072530170411220675173657643020228944184564010181527004237132466302100442896651504623831680125061075952063 : Int) * 549941319871 * 765237456924338722136065563100356482990277967982388127028979502346806911805627088947734937429874390521460515929078336842081659106077589763841 := rfl
  have hBridge31 : (q11EdgeS004G016082F03LogY * q11EdgeS004G016082F03LogP6) = N3.frac (308072530170411220675173657643020228944184564010181527004237132466302100442896651504623831680125061075952063) (420835697075698345035381420222400879086285026573406405460916597386807735060772053100748868026044722829113688080649960391487913703957795712461198730584511) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (549941319871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549941319871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (302435455301457539456641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (185505983 : Int) * (185505983 : Int) * (302435455301457539456641 : Int) = (34412469728796289 : Int) * 549941319871 * 549941319871 := rfl
  have hBridge36 : (q11EdgeS004G016082F03LogY * q11EdgeS004G016082F03LogY) = N3.frac (34412469728796289) (302435455301457539456641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G016082F03LogY ^ 2) = (q11EdgeS004G016082F03LogY * q11EdgeS004G016082F03LogY) := pow_two q11EdgeS004G016082F03LogY
  have hBridge38 : (q11EdgeS004G016082F03LogY ^ 2) = N3.frac (34412469728796289) (302435455301457539456641) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (302435455301457539456641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (302435455301457539456641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 302435455301457539456641 - (34412469728796289 : Int) * 1) * (302435455301457539456641 : Int) = (302435420888987810660352 : Int) * 1 * 302435455301457539456641 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G016082F03LogY ^ 2)) = N3.frac (302435420888987810660352) (302435455301457539456641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (420835697075698345035381420222400879086285026573406405460916597386807735060772053100748868026044722829113688080649960391487913703957795712461198730584511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (302435455301457539456641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (420835649191115262740398295698429363381865628494758019238045122297694622388546477377030477973370430558395648642860462417252808900324566666817479211220992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (302435420888987810660352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (308072530170411220675173657643020228944184564010181527004237132466302100442896651504623831680125061075952063 : Int) * 302435455301457539456641 * (420835649191115262740398295698429363381865628494758019238045122297694622388546477377030477973370430558395648642860462417252808900324566666817479211220992 : Int) = (308072530170411220675173657643020228944184564010181527004237132466302100442896651504623831680125061075952063 : Int) * 420835697075698345035381420222400879086285026573406405460916597386807735060772053100748868026044722829113688080649960391487913703957795712461198730584511 * (302435420888987810660352 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G016082F03LogY * q11EdgeS004G016082F03LogP6) / ((1 : Rat) - (q11EdgeS004G016082F03LogY ^ 2))) = N3.frac (308072530170411220675173657643020228944184564010181527004237132466302100442896651504623831680125061075952063) (420835649191115262740398295698429363381865628494758019238045122297694622388546477377030477973370430558395648642860462417252808900324566666817479211220992) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (420835649191115262740398295698429363381865628494758019238045122297694622388546477377030477973370430558395648642860462417252808900324566666817479211220992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (210417824595557631370199147849214681690932814247379009619022561148847311194273238688515238986685215279197824321430231208626404450162283333408739605610496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (308072530170411220675173657643020228944184564010181527004237132466302100442896651504623831680125061075952063 : Int) * (210417824595557631370199147849214681690932814247379009619022561148847311194273238688515238986685215279197824321430231208626404450162283333408739605610496 : Int) = (308072530170411220675173657643020228944184564010181527004237132466302100442896651504623831680125061075952063 : Int) * 1 * 420835649191115262740398295698429363381865628494758019238045122297694622388546477377030477973370430558395648642860462417252808900324566666817479211220992 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G016082F03LogY * q11EdgeS004G016082F03LogP6) / ((1 : Rat) - (q11EdgeS004G016082F03LogY ^ 2)))) = N3.frac (308072530170411220675173657643020228944184564010181527004237132466302100442896651504623831680125061075952063) (210417824595557631370199147849214681690932814247379009619022561148847311194273238688515238986685215279197824321430231208626404450162283333408739605610496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS004G016082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G016082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G016082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G016082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1100253651709 : Int) * 274877906944 - (275063412927 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS004G016082F03LogUp - q11EdgeS004G016082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1100253651708 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (275063412927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1100253651708 : Int) = (1 : Int) * 1099511627776 * (275063412927 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G016082F03LogUp - q11EdgeS004G016082F03LogDown) / q11EdgeS004G016082F03LogDown) = N3.frac (1) (1100253651708) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (4821510391081012993624334051349831844214654514344667341064454045077028438636752248018102364428353861768594394511772845237073013241015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (210417824595557631370199147849214681690932814247379009619022561148847311194273238688515238986685215279197824321430231208626404450162283333408739605610496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (243032587407869064232580015765842957353027400455722756109971058126918644429385590685235101029621423647473487091251917045963497139937437250087094244480122880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((3252779983055940719561702128897252197127508969890338471230252547372126195339135434841585282290334149206475299705911698988462736168 : Int) * 210417824595557631370199147849214681690932814247379009619022561148847311194273238688515238986685215279197824321430231208626404450162283333408739605610496 - (308072530170411220675173657643020228944184564010181527004237132466302100442896651504623831680125061075952063 : Int) * 4821510391081012993624334051349831844214654514344667341064454045077028438636752248018102364428353861768594394511772845237073013241015) * (243032587407869064232580015765842957353027400455722756109971058126918644429385590685235101029621423647473487091251917045963497139937437250087094244480122880 : Int) = (163959313872466345118743869068645484428148983980591426885772134649977737339885722679102897102520165115383582719148610415690139695449272106059033414369091 : Int) * 4821510391081012993624334051349831844214654514344667341064454045077028438636752248018102364428353861768594394511772845237073013241015 * 210417824595557631370199147849214681690932814247379009619022561148847311194273238688515238986685215279197824321430231208626404450162283333408739605610496 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G016082F03LogY * q11EdgeS004G016082F03LogH0)) - ((2 : Rat) * ((q11EdgeS004G016082F03LogY * q11EdgeS004G016082F03LogP6) / ((1 : Rat) - (q11EdgeS004G016082F03LogY ^ 2))))) = N3.frac (163959313872466345118743869068645484428148983980591426885772134649977737339885722679102897102520165115383582719148610415690139695449272106059033414369091) (243032587407869064232580015765842957353027400455722756109971058126918644429385590685235101029621423647473487091251917045963497139937437250087094244480122880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G016082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (243032587407869064232580015765842957353027400455722756109971058126918644429385590685235101029621423647473487091251917045963497139937437250087094244480122880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (4635478733212834629680252375904902598438785561670737383078976786173222435558044255928709049789837334584684125733412114066381399916409249307386288537600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((163959313872466345118743869068645484428148983980591426885772134649977737339885722679102897102520165115383582719148610415690139695449272106059033414369091 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 243032587407869064232580015765842957353027400455722756109971058126918644429385590685235101029621423647473487091251917045963497139937437250087094244480122880) * (4635478733212834629680252375904902598438785561670737383078976786173222435558044255928709049789837334584684125733412114066381399916409249307386288537600000000000000000000 : Int) = (16068472348091831427153472135410078038140536294964058360547085640677023643962064864391261718612954330565954376723106494112174649965404212728090170446447482628759446177271 : Int) * 243032587407869064232580015765842957353027400455722756109971058126918644429385590685235101029621423647473487091251917045963497139937437250087094244480122880 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G016082F03LogY * q11EdgeS004G016082F03LogH0)) - ((2 : Rat) * ((q11EdgeS004G016082F03LogY * q11EdgeS004G016082F03LogP6) / ((1 : Rat) - (q11EdgeS004G016082F03LogY ^ 2))))) + ((q11EdgeS004G016082F03LogK : Rat) * L2.lo)) = N3.frac (16068472348091831427153472135410078038140536294964058360547085640677023643962064864391261718612954330565954376723106494112174649965404212728090170446447482628759446177271) (4635478733212834629680252375904902598438785561670737383078976786173222435558044255928709049789837334584684125733412114066381399916409249307386288537600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (4821510391081012993624334051349831844214654514344667341064454045077028438636752248018102364428353861768594394511772845237073013241015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (210417824595557631370199147849214681690932814247379009619022561148847311194273238688515238986685215279197824321430231208626404450162283333408739605610496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (243032587407869064232580015765842957353027400455722756109971058126918644429385590685235101029621423647473487091251917045963497139937437250087094244480122880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((3252779983055940719561702128897252197127508969890338471230252547372126195339135434841585282290334149206475299705911698988462736168 : Int) * 210417824595557631370199147849214681690932814247379009619022561148847311194273238688515238986685215279197824321430231208626404450162283333408739605610496 + (308072530170411220675173657643020228944184564010181527004237132466302100442896651504623831680125061075952063 : Int) * 4821510391081012993624334051349831844214654514344667341064454045077028438636752248018102364428353861768594394511772845237073013241015) * (243032587407869064232580015765842957353027400455722756109971058126918644429385590685235101029621423647473487091251917045963497139937437250087094244480122880 : Int) = (163959313872466345118743869068645484428149695628136120535691894301126892716614583745445760621847544903159579877000633506955115376500453194950118863634621 : Int) * 4821510391081012993624334051349831844214654514344667341064454045077028438636752248018102364428353861768594394511772845237073013241015 * 210417824595557631370199147849214681690932814247379009619022561148847311194273238688515238986685215279197824321430231208626404450162283333408739605610496 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G016082F03LogY * q11EdgeS004G016082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G016082F03LogY * q11EdgeS004G016082F03LogP6) / ((1 : Rat) - (q11EdgeS004G016082F03LogY ^ 2))))) = N3.frac (163959313872466345118743869068645484428149695628136120535691894301126892716614583745445760621847544903159579877000633506955115376500453194950118863634621) (243032587407869064232580015765842957353027400455722756109971058126918644429385590685235101029621423647473487091251917045963497139937437250087094244480122880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (243032587407869064232580015765842957353027400455722756109971058126918644429385590685235101029621423647473487091251917045963497139937437250087094244480122880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1100253651708 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (243032587407869064232580015765842957353027400455722756109971058126918644429385590685235101029621423647473487091251917045963497139937437250087094244480122880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((163959313872466345118743869068645484428149695628136120535691894301126892716614583745445760621847544903159579877000633506955115376500453194950118863634621 : Int) * 1100253651708 + (1 : Int) * 243032587407869064232580015765842957353027400455722756109971058126918644429385590685235101029621423647473487091251917045963497139937437250087094244480122880) * (243032587407869064232580015765842957353027400455722756109971058126918644429385590685235101029621423647473487091251917045963497139937437250087094244480122880 : Int) = (163959314093354125886926491939766244538301294838816738594882391387752044201422551156718227063364669929293484638722421713002968787424164753716352365985981 : Int) * 243032587407869064232580015765842957353027400455722756109971058126918644429385590685235101029621423647473487091251917045963497139937437250087094244480122880 * 1100253651708 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G016082F03LogY * q11EdgeS004G016082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G016082F03LogY * q11EdgeS004G016082F03LogP6) / ((1 : Rat) - (q11EdgeS004G016082F03LogY ^ 2))))) + ((q11EdgeS004G016082F03LogUp - q11EdgeS004G016082F03LogDown) / q11EdgeS004G016082F03LogDown)) = N3.frac (163959314093354125886926491939766244538301294838816738594882391387752044201422551156718227063364669929293484638722421713002968787424164753716352365985981) (243032587407869064232580015765842957353027400455722756109971058126918644429385590685235101029621423647473487091251917045963497139937437250087094244480122880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G016082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (243032587407869064232580015765842957353027400455722756109971058126918644429385590685235101029621423647473487091251917045963497139937437250087094244480122880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (4635478733212834629680252375904902598438785561670737383078976786173222435558044255928709049789837334584684125733412114066381399916409249307386288537600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((163959314093354125886926491939766244538301294838816738594882391387752044201422551156718227063364669929293484638722421713002968787424164753716352365985981 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 243032587407869064232580015765842957353027400455722756109971058126918644429385590685235101029621423647473487091251917045963497139937437250087094244480122880) * (4635478733212834629680252375904902598438785561670737383078976786173222435558044255928709049789837334584684125733412114066381399916409249307386288537600000000000000000000 : Int) = (16068472348096044527243181332643477736040794404813748609007364099444273477782625169397521799944355630199745068233644231568204165509308221171492933901863286085074209651209 : Int) * 243032587407869064232580015765842957353027400455722756109971058126918644429385590685235101029621423647473487091251917045963497139937437250087094244480122880 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G016082F03LogY * q11EdgeS004G016082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G016082F03LogY * q11EdgeS004G016082F03LogP6) / ((1 : Rat) - (q11EdgeS004G016082F03LogY ^ 2))))) + ((q11EdgeS004G016082F03LogUp - q11EdgeS004G016082F03LogDown) / q11EdgeS004G016082F03LogDown)) + ((q11EdgeS004G016082F03LogK : Rat) * L2.hi)) = N3.frac (16068472348096044527243181332643477736040794404813748609007364099444273477782625169397521799944355630199745068233644231568204165509308221171492933901863286085074209651209) (4635478733212834629680252375904902598438785561670737383078976786173222435558044255928709049789837334584684125733412114066381399916409249307386288537600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (4635478733212834629680252375904902598438785561670737383078976786173222435558044255928709049789837334584684125733412114066381399916409249307386288537600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3811358697589 : Int) * 4635478733212834629680252375904902598438785561670737383078976786173222435558044255928709049789837334584684125733412114066381399916409249307386288537600000000000000000000 ≤ (16068472348091831427153472135410078038140536294964058360547085640677023643962064864391261718612954330565954376723106494112174649965404212728090170446447482628759446177271 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4517468281543494833261180085538070853300408195044900197732100119866975352465755941452515210071972395513631683635190247124498112757195988895064805798382177907497863479296 rfl
  have hInt114 : (16068472348091831427153472135410078038140536294964058360547085640677023643962064864391261718612954330565954376723106494112174649965404212728090170446447482628759446177271 : Int) * 1099511627776 < ((3811358697589 : Int)+1) * 4635478733212834629680252375904902598438785561670737383078976786173222435558044255928709049789837334584684125733412114066381399916409249307386288537600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118010451669339796419072290366831745138377366625837185346876666306247083092288314476193839717864939071052442098221866941883287159213260412321482739217822092502136520703 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G016082F03LogY * q11EdgeS004G016082F03LogH0)) - ((2 : Rat) * ((q11EdgeS004G016082F03LogY * q11EdgeS004G016082F03LogP6) / ((1 : Rat) - (q11EdgeS004G016082F03LogY ^ 2))))) + ((q11EdgeS004G016082F03LogK : Rat) * L2.lo))) = N3.frac (3811358697589) 1099511627776 := root129_rdn_cert (3811358697589 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (4635478733212834629680252375904902598438785561670737383078976786173222435558044255928709049789837334584684125733412114066381399916409249307386288537600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3811358697591 : Int)-1) * 4635478733212834629680252375904902598438785561670737383078976786173222435558044255928709049789837334584684125733412114066381399916409249307386288537600000000000000000000 < (16068472348096044527243181332643477736040794404813748609007364099444273477782625169397521799944355630199745068233644231568204165509308221171492933901863286085074209651209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4514342085950031280154465342372611906239566407328808692060486436603510970711775580222998423713250976956959525256915994636707030337807154828594978428314671357496796381183 rfl
  have hInt118 : (16068472348096044527243181332643477736040794404813748609007364099444273477782625169397521799944355630199745068233644231568204165509308221171492933901863286085074209651209 : Int) * 1099511627776 ≤ (3811358697591 : Int) * 4635478733212834629680252375904902598438785561670737383078976786173222435558044255928709049789837334584684125733412114066381399916409249307386288537600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 121136647262803349525787033532290692199219154341928691018490349569711464846268675705710626076586357627724600476496119429674369578602094478791310109285328642503203618816 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G016082F03LogY * q11EdgeS004G016082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G016082F03LogY * q11EdgeS004G016082F03LogP6) / ((1 : Rat) - (q11EdgeS004G016082F03LogY ^ 2))))) + ((q11EdgeS004G016082F03LogUp - q11EdgeS004G016082F03LogDown) / q11EdgeS004G016082F03LogDown)) + ((q11EdgeS004G016082F03LogK : Rat) * L2.hi))) = N3.frac (3811358697591) 1099511627776 := root129_rup_cert (3811358697591 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G016082F03LogPositive.lo = N3.frac (3811358697589) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G016082F03LogPositive.hi = N3.frac (3811358697591) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3811358697589 : Int) * 1099511627776 = (3811358697589 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G016082F03LogY * q11EdgeS004G016082F03LogH0)) - ((2 : Rat) * ((q11EdgeS004G016082F03LogY * q11EdgeS004G016082F03LogP6) / ((1 : Rat) - (q11EdgeS004G016082F03LogY ^ 2))))) + ((q11EdgeS004G016082F03LogK : Rat) * L2.lo))) = q11EdgeS004G016082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3811358697591 : Int) * 1099511627776 = (3811358697591 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G016082F03LogY * q11EdgeS004G016082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G016082F03LogY * q11EdgeS004G016082F03LogP6) / ((1 : Rat) - (q11EdgeS004G016082F03LogY ^ 2))))) + ((q11EdgeS004G016082F03LogUp - q11EdgeS004G016082F03LogDown) / q11EdgeS004G016082F03LogDown)) + ((q11EdgeS004G016082F03LogK : Rat) * L2.hi))) = q11EdgeS004G016082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G016082F03LogValue : QI := ⟨((3811358697589 : Rat) / 1099511627776), ((3811358697591 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G016082F03LogValue_exact : logI q11EdgeS004G016082F03LogArgument = q11EdgeS004G016082F03LogValue := by
  refine q11LogI082_exact q11EdgeS004G016082F03LogArgument q11EdgeS004G016082F03LogK q11EdgeS004G016082F03LogPositive q11EdgeS004G016082F03LogValue q11EdgeS004G016082F03LogK_exact q11EdgeS004G016082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082F03LogArgument = N3.frac (930543628601666903349761157911481) (29059876846670990964320814062500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (29059876846670990964320814062500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29059876846670990964320814062499 rfl
  have hInt7 : (0 : Int) * 29059876846670990964320814062500 < (930543628601666903349761157911481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 930543628601666903349761157911480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G016082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G016082F03LogPositive.lo = N3.frac (3811358697589) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G016082F03LogPositive.hi = N3.frac (3811358697591) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G016082F03LogValue.lo = N3.frac (3811358697589) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G016082F03LogValue.hi = N3.frac (3811358697591) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3811358697589 : Int) * 1099511627776 = (3811358697589 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G016082F03LogPositive.lo = q11EdgeS004G016082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3811358697591 : Int) * 1099511627776 = (3811358697591 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G016082F03LogPositive.hi = q11EdgeS004G016082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G016082F03AtanMagnitude : Rat := ((10082885739567772 : Rat) / 1314972119140625)
def q11EdgeS004G016082F03AtanReduced : Rat := ((1314972119140625 : Rat) / 10082885739567772)
def q11EdgeS004G016082F03AtanRatio : Rat := ((-4822997263005272 : Rat) / 41646515077411713)
def q11EdgeS004G016082F03AtanDown : Rat := ((-127332180413 : Rat) / 1099511627776)
def q11EdgeS004G016082F03AtanUp : Rat := ((-31833045103 : Rat) / 274877906944)
def q11EdgeS004G016082F03AtanIndex : Nat := 1
theorem q11EdgeS004G016082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G016082F03AtanArgument = q11EdgeS004G016082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G016082F03AtanArgument = N3.frac (10082885739567772) (1314972119140625) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1314972119140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1314972119140624 rfl
  have hInt5 : (0 : Int) * 1314972119140625 ≤ (10082885739567772 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10082885739567772 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G016082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G016082F03AtanMagnitude = N3.frac (10082885739567772) (1314972119140625) := rfl
  have hInt8 : (1314972119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1314972119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10082885739567772 : Int) * 1314972119140625 = (10082885739567772 : Int) * 1314972119140625 := rfl
  have hBridge11 : q11EdgeS004G016082F03AtanArgument = q11EdgeS004G016082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G016082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G016082F03AtanMagnitude = q11EdgeS004G016082F03AtanReduced := by
  have hBridge1 : q11EdgeS004G016082F03AtanMagnitude = N3.frac (10082885739567772) (1314972119140625) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1314972119140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1314972119140624 rfl
  have hInt5 : (1 : Int) * 1314972119140625 < (10082885739567772 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8767913620427146 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G016082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1314972119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10082885739567772 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10082885739567772 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1314972119140625 * (10082885739567772 : Int) = (1314972119140625 : Int) * 1 * (10082885739567772 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G016082F03AtanMagnitude) = N3.frac (1314972119140625) (10082885739567772) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G016082F03AtanReduced = N3.frac (1314972119140625) (10082885739567772) := rfl
  have hInt14 : (10082885739567772 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (10082885739567772 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1314972119140625 : Int) * 10082885739567772 = (1314972119140625 : Int) * 10082885739567772 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G016082F03AtanMagnitude) = q11EdgeS004G016082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G016082F03AtanIndex_exact : atIdx q11EdgeS004G016082F03AtanReduced = q11EdgeS004G016082F03AtanIndex := by
  have hBridge1 : q11EdgeS004G016082F03AtanReduced = N3.frac (1314972119140625) (10082885739567772) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (10082885739567772 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10082885739567771 rfl
  have hInt12 : (1 : Int) * 10082885739567772 ≤ (1314972119140625 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 436891213557228 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G016082F03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (10082885739567772 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10082885739567771 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1314972119140625 : Int) * 8 < (3 : Int) * 10082885739567772 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19728880265578315 rfl
  have hBridge25 : q11EdgeS004G016082F03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G016082F03AtanIndex]
theorem q11EdgeS004G016082F03AtanRatio_exact : (q11EdgeS004G016082F03AtanReduced - (q11EdgeS004G016082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G016082F03AtanReduced * ((q11EdgeS004G016082F03AtanIndex : Rat) / 4)) = q11EdgeS004G016082F03AtanRatio := by
  have hBridge1 : q11EdgeS004G016082F03AtanReduced = N3.frac (1314972119140625) (10082885739567772) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G016082F03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G016082F03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G016082F03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G016082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (10082885739567772 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5041442869783886 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1314972119140625 : Int) * 4 - (1 : Int) * 10082885739567772) * (5041442869783886 : Int) = (-602874657875659 : Int) * 10082885739567772 * 4 := rfl
  have hBridge16 : (q11EdgeS004G016082F03AtanReduced - ((q11EdgeS004G016082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-602874657875659) (5041442869783886) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (10082885739567772 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40331542958271088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1314972119140625 : Int) * (1 : Int) * (40331542958271088 : Int) = (1314972119140625 : Int) * 10082885739567772 * 4 := rfl
  have hBridge22 : (q11EdgeS004G016082F03AtanReduced * ((q11EdgeS004G016082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (1314972119140625) (40331542958271088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40331542958271088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40331542958271088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 40331542958271088 + (1314972119140625 : Int) * 1) * (40331542958271088 : Int) = (41646515077411713 : Int) * 1 * 40331542958271088 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G016082F03AtanReduced * ((q11EdgeS004G016082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (41646515077411713) (40331542958271088) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5041442869783886 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (40331542958271088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (41646515077411713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41646515077411713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-602874657875659 : Int) * 40331542958271088 * (41646515077411713 : Int) = (-4822997263005272 : Int) * 5041442869783886 * (41646515077411713 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G016082F03AtanReduced - ((q11EdgeS004G016082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G016082F03AtanReduced * ((q11EdgeS004G016082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-4822997263005272) (41646515077411713) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G016082F03AtanRatio = N3.frac (-4822997263005272) (41646515077411713) := rfl
  have hInt35 : (41646515077411713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (41646515077411713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-4822997263005272 : Int) * 41646515077411713 = (-4822997263005272 : Int) * 41646515077411713 := rfl
  have hBridge38 : ((q11EdgeS004G016082F03AtanReduced - ((q11EdgeS004G016082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G016082F03AtanReduced * ((q11EdgeS004G016082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G016082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G016082F03AtanDown_exact : rdn q11EdgeS004G016082F03AtanRatio = q11EdgeS004G016082F03AtanDown := by
  have hBridge1 : q11EdgeS004G016082F03AtanRatio = N3.frac (-4822997263005272) (41646515077411713) := rfl
  have hInt2 : 0 < (41646515077411713 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-127332180413 : Int) * 41646515077411713 ≤ (-4822997263005272 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3593498405742397 rfl
  have hInt4 : (-4822997263005272 : Int) * 1099511627776 < ((-127332180413 : Int)+1) * 41646515077411713 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38053016671669315 rfl
  have hBridge5 : (rdn q11EdgeS004G016082F03AtanRatio) = N3.frac (-127332180413) 1099511627776 := root129_rdn_cert (-127332180413 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G016082F03AtanDown = N3.frac (-127332180413) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-127332180413 : Int) * 1099511627776 = (-127332180413 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G016082F03AtanRatio) = q11EdgeS004G016082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G016082F03AtanUp_exact : rup q11EdgeS004G016082F03AtanRatio = q11EdgeS004G016082F03AtanUp := by
  have hBridge1 : q11EdgeS004G016082F03AtanRatio = N3.frac (-4822997263005272) (41646515077411713) := rfl
  have hInt2 : 0 < (41646515077411713 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-127332180412 : Int)-1) * 41646515077411713 < (-4822997263005272 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3593498405742396 rfl
  have hInt4 : (-4822997263005272 : Int) * 1099511627776 ≤ (-127332180412 : Int) * 41646515077411713 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38053016671669316 rfl
  have hBridge5 : (rup q11EdgeS004G016082F03AtanRatio) = N3.frac (-127332180412) 1099511627776 := root129_rup_cert (-127332180412 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G016082F03AtanUp = N3.frac (-31833045103) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-127332180412 : Int) * 274877906944 = (-31833045103 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G016082F03AtanRatio) = q11EdgeS004G016082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G016082F03AtanH0 : Rat := ((8907814929464726953468671605385460475777599259998422798261138326208287419134476883760091908395905938330807475773780782614413 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G016082F03AtanH1 : Rat := ((2447401045541125832210169276683484262196397452012404355029876869983024220951907603287023538777049883 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G016082F03AtanH2 : Rat := ((1212816489218989905852028217816344915216639465397560658256531956011442502013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G016082F03AtanH3 : Rat := ((143195954079012762177056060751834955147331921162479 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G016082F03AtanH4 : Rat := ((13152262658242361894112815 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G016082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G016082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G016082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G016082F03AtanP1 : Rat := ((16213484168728780850569 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G016082F03AtanP2 : Rat := ((262877068889618805789815232111340075107623761 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G016082F03AtanP3 : Rat := ((4262153194763659621088698003140137087716843326721466236758014770009 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G016082F03AtanP4 : Rat := ((69104353347997391398797724573234048537567907484424487817298393850826404254627023931785121 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G016082F03AtanP5 : Rat := ((1120422338997995429360680543358963812920864123647925309984372764583145360841045919459206094266323807116918583849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G016082F03AtanP6 : Rat := ((18165949855634070222887223919651648443951179037515790167796731940481812599109807854507945001627223508128525042344184223799797165860081 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G016082F03AtanH6_exact : hsum (-q11EdgeS004G016082F03AtanDown ^ 2) 6 0 = q11EdgeS004G016082F03AtanH6 := by
  have hBridge1 : q11EdgeS004G016082F03AtanDown = N3.frac (-127332180413) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-127332180413 : Int) * (-127332180413 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16213484168728780850569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G016082F03AtanDown * q11EdgeS004G016082F03AtanDown) = N3.frac (16213484168728780850569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F03AtanDown ^ 2) = (q11EdgeS004G016082F03AtanDown * q11EdgeS004G016082F03AtanDown) := pow_two q11EdgeS004G016082F03AtanDown
  have hBridge8 : (q11EdgeS004G016082F03AtanDown ^ 2) = N3.frac (16213484168728780850569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082F03AtanDown ^ 2)) = N3.frac (-16213484168728780850569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16213484168728780850569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G016082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G016082F03AtanH5_exact : hsum (-q11EdgeS004G016082F03AtanDown ^ 2) 5 1 = q11EdgeS004G016082F03AtanH5 := by
  have hBridge1 : q11EdgeS004G016082F03AtanDown = N3.frac (-127332180413) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-127332180413 : Int) * (-127332180413 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16213484168728780850569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G016082F03AtanDown * q11EdgeS004G016082F03AtanDown) = N3.frac (16213484168728780850569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F03AtanDown ^ 2) = (q11EdgeS004G016082F03AtanDown * q11EdgeS004G016082F03AtanDown) := pow_two q11EdgeS004G016082F03AtanDown
  have hBridge8 : (q11EdgeS004G016082F03AtanDown ^ 2) = N3.frac (16213484168728780850569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082F03AtanDown ^ 2)) = N3.frac (-16213484168728780850569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16213484168728780850569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-16213484168728780850569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G016082F03AtanDown ^ 2)) * q11EdgeS004G016082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G016082F03AtanDown ^ 2)) * q11EdgeS004G016082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G016082F03AtanDown ^ 2)) * q11EdgeS004G016082F03AtanH6)) = q11EdgeS004G016082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082F03AtanDown ^ 2) 5 0 q11EdgeS004G016082F03AtanH6 q11EdgeS004G016082F03AtanH5 q11EdgeS004G016082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_34656294f74c8e8e : q11EdgeS004G016082F03AtanH4 = N3.frac (13152262658242361894112815) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G016082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082F03AtanH4_exact : hsum (-q11EdgeS004G016082F03AtanDown ^ 2) 4 2 = q11EdgeS004G016082F03AtanH4 := by
  have hBridge1 : q11EdgeS004G016082F03AtanDown = N3.frac (-127332180413) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-127332180413 : Int) * (-127332180413 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16213484168728780850569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G016082F03AtanDown * q11EdgeS004G016082F03AtanDown) = N3.frac (16213484168728780850569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F03AtanDown ^ 2) = (q11EdgeS004G016082F03AtanDown * q11EdgeS004G016082F03AtanDown) := pow_two q11EdgeS004G016082F03AtanDown
  have hBridge8 : (q11EdgeS004G016082F03AtanDown ^ 2) = N3.frac (16213484168728780850569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082F03AtanDown ^ 2)) = N3.frac (-16213484168728780850569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16213484168728780850569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082F03AtanH4 = N3.frac (13152262658242361894112815) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_34656294f74c8e8e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-16213484168728780850569 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-16213484168728780850569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G016082F03AtanDown ^ 2)) * q11EdgeS004G016082F03AtanH5) = N3.frac (-16213484168728780850569) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-16213484168728780850569 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13152262658242361894112815 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G016082F03AtanDown ^ 2)) * q11EdgeS004G016082F03AtanH5)) = N3.frac (13152262658242361894112815) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13152262658242361894112815 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13152262658242361894112815 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G016082F03AtanDown ^ 2)) * q11EdgeS004G016082F03AtanH5)) = q11EdgeS004G016082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082F03AtanDown ^ 2) 4 1 q11EdgeS004G016082F03AtanH5 q11EdgeS004G016082F03AtanH4 q11EdgeS004G016082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d92c8ead967b2851 : q11EdgeS004G016082F03AtanH3 = N3.frac (143195954079012762177056060751834955147331921162479) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G016082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082F03AtanH3_exact : hsum (-q11EdgeS004G016082F03AtanDown ^ 2) 3 3 = q11EdgeS004G016082F03AtanH3 := by
  have hBridge1 : q11EdgeS004G016082F03AtanDown = N3.frac (-127332180413) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-127332180413 : Int) * (-127332180413 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16213484168728780850569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G016082F03AtanDown * q11EdgeS004G016082F03AtanDown) = N3.frac (16213484168728780850569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F03AtanDown ^ 2) = (q11EdgeS004G016082F03AtanDown * q11EdgeS004G016082F03AtanDown) := pow_two q11EdgeS004G016082F03AtanDown
  have hBridge8 : (q11EdgeS004G016082F03AtanDown ^ 2) = N3.frac (16213484168728780850569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082F03AtanDown ^ 2)) = N3.frac (-16213484168728780850569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16213484168728780850569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082F03AtanH3 = N3.frac (143195954079012762177056060751834955147331921162479) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d92c8ead967b2851
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082F03AtanH4 = N3.frac (13152262658242361894112815) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_34656294f74c8e8e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-16213484168728780850569 : Int) * (13152262658242361894112815 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-213244002392375246444105383868151971229342941735 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G016082F03AtanDown ^ 2)) * q11EdgeS004G016082F03AtanH4) = N3.frac (-213244002392375246444105383868151971229342941735) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-213244002392375246444105383868151971229342941735 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143195954079012762177056060751834955147331921162479 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G016082F03AtanDown ^ 2)) * q11EdgeS004G016082F03AtanH4)) = N3.frac (143195954079012762177056060751834955147331921162479) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143195954079012762177056060751834955147331921162479 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143195954079012762177056060751834955147331921162479 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G016082F03AtanDown ^ 2)) * q11EdgeS004G016082F03AtanH4)) = q11EdgeS004G016082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082F03AtanDown ^ 2) 3 2 q11EdgeS004G016082F03AtanH4 q11EdgeS004G016082F03AtanH3 q11EdgeS004G016082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8493c69c5278e37b : q11EdgeS004G016082F03AtanH2 = N3.frac (1212816489218989905852028217816344915216639465397560658256531956011442502013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G016082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082F03AtanH2_exact : hsum (-q11EdgeS004G016082F03AtanDown ^ 2) 2 4 = q11EdgeS004G016082F03AtanH2 := by
  have hBridge1 : q11EdgeS004G016082F03AtanDown = N3.frac (-127332180413) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-127332180413 : Int) * (-127332180413 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16213484168728780850569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G016082F03AtanDown * q11EdgeS004G016082F03AtanDown) = N3.frac (16213484168728780850569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F03AtanDown ^ 2) = (q11EdgeS004G016082F03AtanDown * q11EdgeS004G016082F03AtanDown) := pow_two q11EdgeS004G016082F03AtanDown
  have hBridge8 : (q11EdgeS004G016082F03AtanDown ^ 2) = N3.frac (16213484168728780850569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082F03AtanDown ^ 2)) = N3.frac (-16213484168728780850569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16213484168728780850569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082F03AtanH2 = N3.frac (1212816489218989905852028217816344915216639465397560658256531956011442502013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8493c69c5278e37b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082F03AtanH3 = N3.frac (143195954079012762177056060751834955147331921162479) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d92c8ead967b2851
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-16213484168728780850569 : Int) * (143195954079012762177056060751834955147331921162479 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2321705334486086909839390039699523250361375027448655944348228296868600551 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G016082F03AtanDown ^ 2)) * q11EdgeS004G016082F03AtanH3) = N3.frac (-2321705334486086909839390039699523250361375027448655944348228296868600551) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2321705334486086909839390039699523250361375027448655944348228296868600551 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1212816489218989905852028217816344915216639465397560658256531956011442502013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G016082F03AtanDown ^ 2)) * q11EdgeS004G016082F03AtanH3)) = N3.frac (1212816489218989905852028217816344915216639465397560658256531956011442502013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1212816489218989905852028217816344915216639465397560658256531956011442502013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1212816489218989905852028217816344915216639465397560658256531956011442502013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G016082F03AtanDown ^ 2)) * q11EdgeS004G016082F03AtanH3)) = q11EdgeS004G016082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082F03AtanDown ^ 2) 2 3 q11EdgeS004G016082F03AtanH3 q11EdgeS004G016082F03AtanH2 q11EdgeS004G016082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_aa67391c9259d703 : q11EdgeS004G016082F03AtanH1 = N3.frac (2447401045541125832210169276683484262196397452012404355029876869983024220951907603287023538777049883) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G016082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082F03AtanH1_exact : hsum (-q11EdgeS004G016082F03AtanDown ^ 2) 1 5 = q11EdgeS004G016082F03AtanH1 := by
  have hBridge1 : q11EdgeS004G016082F03AtanDown = N3.frac (-127332180413) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-127332180413 : Int) * (-127332180413 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16213484168728780850569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G016082F03AtanDown * q11EdgeS004G016082F03AtanDown) = N3.frac (16213484168728780850569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F03AtanDown ^ 2) = (q11EdgeS004G016082F03AtanDown * q11EdgeS004G016082F03AtanDown) := pow_two q11EdgeS004G016082F03AtanDown
  have hBridge8 : (q11EdgeS004G016082F03AtanDown ^ 2) = N3.frac (16213484168728780850569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082F03AtanDown ^ 2)) = N3.frac (-16213484168728780850569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16213484168728780850569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082F03AtanH1 = N3.frac (2447401045541125832210169276683484262196397452012404355029876869983024220951907603287023538777049883) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_aa67391c9259d703
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082F03AtanH2 = N3.frac (1212816489218989905852028217816344915216639465397560658256531956011442502013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8493c69c5278e37b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-16213484168728780850569 : Int) * (1212816489218989905852028217816344915216639465397560658256531956011442502013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-19663980947525312956080793942348430169726271309529594258956187051639562324732231989497671634695397 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G016082F03AtanDown ^ 2)) * q11EdgeS004G016082F03AtanH2) = N3.frac (-19663980947525312956080793942348430169726271309529594258956187051639562324732231989497671634695397) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-19663980947525312956080793942348430169726271309529594258956187051639562324732231989497671634695397 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2447401045541125832210169276683484262196397452012404355029876869983024220951907603287023538777049883 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G016082F03AtanDown ^ 2)) * q11EdgeS004G016082F03AtanH2)) = N3.frac (2447401045541125832210169276683484262196397452012404355029876869983024220951907603287023538777049883) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2447401045541125832210169276683484262196397452012404355029876869983024220951907603287023538777049883 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2447401045541125832210169276683484262196397452012404355029876869983024220951907603287023538777049883 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G016082F03AtanDown ^ 2)) * q11EdgeS004G016082F03AtanH2)) = q11EdgeS004G016082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082F03AtanDown ^ 2) 1 4 q11EdgeS004G016082F03AtanH2 q11EdgeS004G016082F03AtanH1 q11EdgeS004G016082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2ef40df9d48f638a : q11EdgeS004G016082F03AtanH0 = N3.frac (8907814929464726953468671605385460475777599259998422798261138326208287419134476883760091908395905938330807475773780782614413) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G016082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082F03AtanH0_exact : hsum (-q11EdgeS004G016082F03AtanDown ^ 2) 0 6 = q11EdgeS004G016082F03AtanH0 := by
  have hBridge1 : q11EdgeS004G016082F03AtanDown = N3.frac (-127332180413) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-127332180413 : Int) * (-127332180413 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16213484168728780850569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G016082F03AtanDown * q11EdgeS004G016082F03AtanDown) = N3.frac (16213484168728780850569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082F03AtanDown ^ 2) = (q11EdgeS004G016082F03AtanDown * q11EdgeS004G016082F03AtanDown) := pow_two q11EdgeS004G016082F03AtanDown
  have hBridge8 : (q11EdgeS004G016082F03AtanDown ^ 2) = N3.frac (16213484168728780850569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082F03AtanDown ^ 2)) = N3.frac (-16213484168728780850569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16213484168728780850569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082F03AtanH0 = N3.frac (8907814929464726953468671605385460475777599259998422798261138326208287419134476883760091908395905938330807475773780782614413) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2ef40df9d48f638a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082F03AtanH1 = N3.frac (2447401045541125832210169276683484262196397452012404355029876869983024220951907603287023538777049883) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_aa67391c9259d703
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-16213484168728780850569 : Int) * (2447401045541125832210169276683484262196397452012404355029876869983024220951907603287023538777049883 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-39680898106411309689088325604975668774831312154836673697096344205056591153877855631629240719771647594597015111789281933427 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G016082F03AtanDown ^ 2)) * q11EdgeS004G016082F03AtanH1) = N3.frac (-39680898106411309689088325604975668774831312154836673697096344205056591153877855631629240719771647594597015111789281933427) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-39680898106411309689088325604975668774831312154836673697096344205056591153877855631629240719771647594597015111789281933427 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8907814929464726953468671605385460475777599259998422798261138326208287419134476883760091908395905938330807475773780782614413 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G016082F03AtanDown ^ 2)) * q11EdgeS004G016082F03AtanH1)) = N3.frac (8907814929464726953468671605385460475777599259998422798261138326208287419134476883760091908395905938330807475773780782614413) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8907814929464726953468671605385460475777599259998422798261138326208287419134476883760091908395905938330807475773780782614413 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8907814929464726953468671605385460475777599259998422798261138326208287419134476883760091908395905938330807475773780782614413 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G016082F03AtanDown ^ 2)) * q11EdgeS004G016082F03AtanH1)) = q11EdgeS004G016082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082F03AtanDown ^ 2) 0 5 q11EdgeS004G016082F03AtanH1 q11EdgeS004G016082F03AtanH0 q11EdgeS004G016082F03AtanH1_exact hBridge33
theorem q11EdgeS004G016082F03AtanP0_exact : (q11EdgeS004G016082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G016082F03AtanP0 := by
  have hBridge1 : q11EdgeS004G016082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G016082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6d0bf85f8c68c308 : q11EdgeS004G016082F03AtanP1 = N3.frac (16213484168728780850569) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G016082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082F03AtanP1_exact : (q11EdgeS004G016082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G016082F03AtanP1 := by
  have hBridge1 : q11EdgeS004G016082F03AtanP1 = N3.frac (16213484168728780850569) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6d0bf85f8c68c308
  have hBridge2 : q11EdgeS004G016082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G016082F03AtanDown = N3.frac (-127332180413) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-127332180413 : Int) * (-127332180413 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16213484168728780850569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G016082F03AtanDown * q11EdgeS004G016082F03AtanDown) = N3.frac (16213484168728780850569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082F03AtanDown ^ 2) = (q11EdgeS004G016082F03AtanDown * q11EdgeS004G016082F03AtanDown) := pow_two q11EdgeS004G016082F03AtanDown
  have hBridge10 : (q11EdgeS004G016082F03AtanDown ^ 2) = N3.frac (16213484168728780850569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (16213484168728780850569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16213484168728780850569 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082F03AtanP0 * (q11EdgeS004G016082F03AtanDown ^ 2)) = N3.frac (16213484168728780850569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16213484168728780850569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (16213484168728780850569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082F03AtanP0 * (q11EdgeS004G016082F03AtanDown ^ 2)) = q11EdgeS004G016082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082F03AtanDown ^ 2) 0 q11EdgeS004G016082F03AtanP0 q11EdgeS004G016082F03AtanP1 q11EdgeS004G016082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1a8159f3dbb477d6 : q11EdgeS004G016082F03AtanP2 = N3.frac (262877068889618805789815232111340075107623761) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G016082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082F03AtanP2_exact : (q11EdgeS004G016082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G016082F03AtanP2 := by
  have hBridge1 : q11EdgeS004G016082F03AtanP2 = N3.frac (262877068889618805789815232111340075107623761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1a8159f3dbb477d6
  have hBridge2 : q11EdgeS004G016082F03AtanP1 = N3.frac (16213484168728780850569) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6d0bf85f8c68c308
  have hBridge3 : q11EdgeS004G016082F03AtanDown = N3.frac (-127332180413) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-127332180413 : Int) * (-127332180413 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16213484168728780850569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G016082F03AtanDown * q11EdgeS004G016082F03AtanDown) = N3.frac (16213484168728780850569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082F03AtanDown ^ 2) = (q11EdgeS004G016082F03AtanDown * q11EdgeS004G016082F03AtanDown) := pow_two q11EdgeS004G016082F03AtanDown
  have hBridge10 : (q11EdgeS004G016082F03AtanDown ^ 2) = N3.frac (16213484168728780850569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16213484168728780850569 : Int) * (16213484168728780850569 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (262877068889618805789815232111340075107623761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082F03AtanP1 * (q11EdgeS004G016082F03AtanDown ^ 2)) = N3.frac (262877068889618805789815232111340075107623761) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (262877068889618805789815232111340075107623761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (262877068889618805789815232111340075107623761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082F03AtanP1 * (q11EdgeS004G016082F03AtanDown ^ 2)) = q11EdgeS004G016082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082F03AtanDown ^ 2) 1 q11EdgeS004G016082F03AtanP1 q11EdgeS004G016082F03AtanP2 q11EdgeS004G016082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2889da62c23bd196 : q11EdgeS004G016082F03AtanP3 = N3.frac (4262153194763659621088698003140137087716843326721466236758014770009) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G016082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082F03AtanP3_exact : (q11EdgeS004G016082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G016082F03AtanP3 := by
  have hBridge1 : q11EdgeS004G016082F03AtanP3 = N3.frac (4262153194763659621088698003140137087716843326721466236758014770009) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2889da62c23bd196
  have hBridge2 : q11EdgeS004G016082F03AtanP2 = N3.frac (262877068889618805789815232111340075107623761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1a8159f3dbb477d6
  have hBridge3 : q11EdgeS004G016082F03AtanDown = N3.frac (-127332180413) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-127332180413 : Int) * (-127332180413 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16213484168728780850569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G016082F03AtanDown * q11EdgeS004G016082F03AtanDown) = N3.frac (16213484168728780850569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082F03AtanDown ^ 2) = (q11EdgeS004G016082F03AtanDown * q11EdgeS004G016082F03AtanDown) := pow_two q11EdgeS004G016082F03AtanDown
  have hBridge10 : (q11EdgeS004G016082F03AtanDown ^ 2) = N3.frac (16213484168728780850569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (262877068889618805789815232111340075107623761 : Int) * (16213484168728780850569 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4262153194763659621088698003140137087716843326721466236758014770009 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082F03AtanP2 * (q11EdgeS004G016082F03AtanDown ^ 2)) = N3.frac (4262153194763659621088698003140137087716843326721466236758014770009) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4262153194763659621088698003140137087716843326721466236758014770009 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4262153194763659621088698003140137087716843326721466236758014770009 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082F03AtanP2 * (q11EdgeS004G016082F03AtanDown ^ 2)) = q11EdgeS004G016082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082F03AtanDown ^ 2) 2 q11EdgeS004G016082F03AtanP2 q11EdgeS004G016082F03AtanP3 q11EdgeS004G016082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_34960de68ffad618 : q11EdgeS004G016082F03AtanP4 = N3.frac (69104353347997391398797724573234048537567907484424487817298393850826404254627023931785121) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G016082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082F03AtanP4_exact : (q11EdgeS004G016082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G016082F03AtanP4 := by
  have hBridge1 : q11EdgeS004G016082F03AtanP4 = N3.frac (69104353347997391398797724573234048537567907484424487817298393850826404254627023931785121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_34960de68ffad618
  have hBridge2 : q11EdgeS004G016082F03AtanP3 = N3.frac (4262153194763659621088698003140137087716843326721466236758014770009) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2889da62c23bd196
  have hBridge3 : q11EdgeS004G016082F03AtanDown = N3.frac (-127332180413) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-127332180413 : Int) * (-127332180413 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16213484168728780850569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G016082F03AtanDown * q11EdgeS004G016082F03AtanDown) = N3.frac (16213484168728780850569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082F03AtanDown ^ 2) = (q11EdgeS004G016082F03AtanDown * q11EdgeS004G016082F03AtanDown) := pow_two q11EdgeS004G016082F03AtanDown
  have hBridge10 : (q11EdgeS004G016082F03AtanDown ^ 2) = N3.frac (16213484168728780850569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4262153194763659621088698003140137087716843326721466236758014770009 : Int) * (16213484168728780850569 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (69104353347997391398797724573234048537567907484424487817298393850826404254627023931785121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082F03AtanP3 * (q11EdgeS004G016082F03AtanDown ^ 2)) = N3.frac (69104353347997391398797724573234048537567907484424487817298393850826404254627023931785121) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (69104353347997391398797724573234048537567907484424487817298393850826404254627023931785121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (69104353347997391398797724573234048537567907484424487817298393850826404254627023931785121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082F03AtanP3 * (q11EdgeS004G016082F03AtanDown ^ 2)) = q11EdgeS004G016082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082F03AtanDown ^ 2) 3 q11EdgeS004G016082F03AtanP3 q11EdgeS004G016082F03AtanP4 q11EdgeS004G016082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_68827b76b2961018 : q11EdgeS004G016082F03AtanP5 = N3.frac (1120422338997995429360680543358963812920864123647925309984372764583145360841045919459206094266323807116918583849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G016082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082F03AtanP5_exact : (q11EdgeS004G016082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G016082F03AtanP5 := by
  have hBridge1 : q11EdgeS004G016082F03AtanP5 = N3.frac (1120422338997995429360680543358963812920864123647925309984372764583145360841045919459206094266323807116918583849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_68827b76b2961018
  have hBridge2 : q11EdgeS004G016082F03AtanP4 = N3.frac (69104353347997391398797724573234048537567907484424487817298393850826404254627023931785121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_34960de68ffad618
  have hBridge3 : q11EdgeS004G016082F03AtanDown = N3.frac (-127332180413) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-127332180413 : Int) * (-127332180413 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16213484168728780850569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G016082F03AtanDown * q11EdgeS004G016082F03AtanDown) = N3.frac (16213484168728780850569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082F03AtanDown ^ 2) = (q11EdgeS004G016082F03AtanDown * q11EdgeS004G016082F03AtanDown) := pow_two q11EdgeS004G016082F03AtanDown
  have hBridge10 : (q11EdgeS004G016082F03AtanDown ^ 2) = N3.frac (16213484168728780850569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (69104353347997391398797724573234048537567907484424487817298393850826404254627023931785121 : Int) * (16213484168728780850569 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1120422338997995429360680543358963812920864123647925309984372764583145360841045919459206094266323807116918583849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082F03AtanP4 * (q11EdgeS004G016082F03AtanDown ^ 2)) = N3.frac (1120422338997995429360680543358963812920864123647925309984372764583145360841045919459206094266323807116918583849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1120422338997995429360680543358963812920864123647925309984372764583145360841045919459206094266323807116918583849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1120422338997995429360680543358963812920864123647925309984372764583145360841045919459206094266323807116918583849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082F03AtanP4 * (q11EdgeS004G016082F03AtanDown ^ 2)) = q11EdgeS004G016082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082F03AtanDown ^ 2) 4 q11EdgeS004G016082F03AtanP4 q11EdgeS004G016082F03AtanP5 q11EdgeS004G016082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_959c87bdac29918b : q11EdgeS004G016082F03AtanP6 = N3.frac (18165949855634070222887223919651648443951179037515790167796731940481812599109807854507945001627223508128525042344184223799797165860081) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G016082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082F03AtanP6_exact : (q11EdgeS004G016082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G016082F03AtanP6 := by
  have hBridge1 : q11EdgeS004G016082F03AtanP6 = N3.frac (18165949855634070222887223919651648443951179037515790167796731940481812599109807854507945001627223508128525042344184223799797165860081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_959c87bdac29918b
  have hBridge2 : q11EdgeS004G016082F03AtanP5 = N3.frac (1120422338997995429360680543358963812920864123647925309984372764583145360841045919459206094266323807116918583849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_68827b76b2961018
  have hBridge3 : q11EdgeS004G016082F03AtanDown = N3.frac (-127332180413) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-127332180413 : Int) * (-127332180413 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16213484168728780850569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G016082F03AtanDown * q11EdgeS004G016082F03AtanDown) = N3.frac (16213484168728780850569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082F03AtanDown ^ 2) = (q11EdgeS004G016082F03AtanDown * q11EdgeS004G016082F03AtanDown) := pow_two q11EdgeS004G016082F03AtanDown
  have hBridge10 : (q11EdgeS004G016082F03AtanDown ^ 2) = N3.frac (16213484168728780850569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1120422338997995429360680543358963812920864123647925309984372764583145360841045919459206094266323807116918583849 : Int) * (16213484168728780850569 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (18165949855634070222887223919651648443951179037515790167796731940481812599109807854507945001627223508128525042344184223799797165860081 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082F03AtanP5 * (q11EdgeS004G016082F03AtanDown ^ 2)) = N3.frac (18165949855634070222887223919651648443951179037515790167796731940481812599109807854507945001627223508128525042344184223799797165860081) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18165949855634070222887223919651648443951179037515790167796731940481812599109807854507945001627223508128525042344184223799797165860081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (18165949855634070222887223919651648443951179037515790167796731940481812599109807854507945001627223508128525042344184223799797165860081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082F03AtanP5 * (q11EdgeS004G016082F03AtanDown ^ 2)) = q11EdgeS004G016082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082F03AtanDown ^ 2) 5 q11EdgeS004G016082F03AtanP5 q11EdgeS004G016082F03AtanP6 q11EdgeS004G016082F03AtanP5_exact hBridge19
def q11EdgeS004G016082F03AtanSeries : QI := ⟨((-17825936979339187627032818208638416048798016541703311684706395078659803114883349468983047363621539451554118651367701786467572848247775812991004386250680267394517 : Rat) / (45045 * 2 ^ 520)), ((-17825936979182538611253403955048309804855006963340524248593012114846706124688914996909606333239509430291180336654803960225013415078368902828596259145885347787307 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G016082F03AtanShifted : QI := ⟨((1912193620105280696171452250695905195110327473692147957824411419296148627547119316056746884885632042515145255813653662726563509143329442915833178219301006323353075189985315899 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1912193620120219910504856702465799752925342246093710533506601806727107583537014953434719852327017067361298421032626159395523293223456793285543174161821353520670904045916910533 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G016082F03AtanPositive : QI := ⟨((21249179358340277019468111925399598704004090567838216024381180519945509570647686699173886095372870284125378404965226935014705922236275302121560597816793590622814015686229101627 : Rat) / (4295825958251953125 * 2 ^ 520)), ((21249179358355216233875241317135834117086477405186578201969170227858473453358719766389804236243779591633890020838609608063096551659665624190575689419868641585175436304792417221 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G016082F03AtanValue : QI := ⟨((1584519417435 : Rat) / 1099511627776), ((792259708719 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_10814037849bb262 : q11EdgeS004G016082F03AtanSeries.lo = N3.frac (-17825936979339187627032818208638416048798016541703311684706395078659803114883349468983047363621539451554118651367701786467572848247775812991004386250680267394517) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G016082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_25069829e77b83ec : q11EdgeS004G016082F03AtanSeries.hi = N3.frac (-17825936979182538611253403955048309804855006963340524248593012114846706124688914996909606333239509430291180336654803960225013415078368902828596259145885347787307) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G016082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082F03AtanSeries_exact : atser q11EdgeS004G016082F03AtanRatio = q11EdgeS004G016082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G016082F03AtanRatio q11EdgeS004G016082F03AtanDown q11EdgeS004G016082F03AtanUp q11EdgeS004G016082F03AtanH0 q11EdgeS004G016082F03AtanP6 q11EdgeS004G016082F03AtanSeries
    q11EdgeS004G016082F03AtanDown_exact q11EdgeS004G016082F03AtanUp_exact q11EdgeS004G016082F03AtanH0_exact q11EdgeS004G016082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082F03AtanDown = N3.frac (-127332180413) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G016082F03AtanUp = N3.frac (-31833045103) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G016082F03AtanH0 = N3.frac (8907814929464726953468671605385460475777599259998422798261138326208287419134476883760091908395905938330807475773780782614413) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2ef40df9d48f638a
  have hBridge7 : q11EdgeS004G016082F03AtanP6 = N3.frac (18165949855634070222887223919651648443951179037515790167796731940481812599109807854507945001627223508128525042344184223799797165860081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_959c87bdac29918b
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-127332180413 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127332180412 rfl
  have hBridge11 : q11EdgeS004G016082F03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-127332180413 : Int) * (8907814929464726953468671605385460475777599259998422798261138326208287419134476883760091908395905938330807475773780782614413 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-1134251497684217481958856749000391795708794085438134465843639568039502499868989358871318052689328964370116429581196181386970769930092569 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G016082F03AtanDown * q11EdgeS004G016082F03AtanH0) = N3.frac (-1134251497684217481958856749000391795708794085438134465843639568039502499868989358871318052689328964370116429581196181386970769930092569) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G016082F03AtanDown) = N3.frac (127332180413) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-127332180413) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (127332180413 : Int) * (18165949855634070222887223919651648443951179037515790167796731940481812599109807854507945001627223508128525042344184223799797165860081 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2313110004391108734130187117889812715778042247769024288982145014157229740015106496927970108289079202309296122683358130026184141116101918206793453 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G016082F03AtanDown) * q11EdgeS004G016082F03AtanP6) = N3.frac (2313110004391108734130187117889812715778042247769024288982145014157229740015106496927970108289079202309296122683358130026184141116101918206793453) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2313110004391108734130187117889812715778042247769024288982145014157229740015106496927970108289079202309296122683358130026184141116101918206793453 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2313110004391108734130187117889812715778042247769024288982145014157229740015106496927970108289079202309296122683358130026184141116101918206793453 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G016082F03AtanDown) * q11EdgeS004G016082F03AtanP6) / (13 : Rat)) = N3.frac (2313110004391108734130187117889812715778042247769024288982145014157229740015106496927970108289079202309296122683358130026184141116101918206793453) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-1134251497684217481958856749000391795708794085438134465843639568039502499868989358871318052689328964370116429581196181386970769930092569 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2313110004391108734130187117889812715778042247769024288982145014157229740015106496927970108289079202309296122683358130026184141116101918206793453 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-17825936979339187627032818208638416048798016541703311684706395078659803114883349468983047363621539451554118651367701786467572848247775812991004386250680267394517 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G016082F03AtanDown * q11EdgeS004G016082F03AtanH0) - (((-q11EdgeS004G016082F03AtanDown) * q11EdgeS004G016082F03AtanP6) / (13 : Rat))) = N3.frac (-17825936979339187627032818208638416048798016541703311684706395078659803114883349468983047363621539451554118651367701786467572848247775812991004386250680267394517) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-1134251497684217481958856749000391795708794085438134465843639568039502499868989358871318052689328964370116429581196181386970769930092569 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2313110004391108734130187117889812715778042247769024288982145014157229740015106496927970108289079202309296122683358130026184141116101918206793453 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-17825936979323157774702387825110893852071040139582969851929355740337156849935239866884742675597828618703675332495698364337377176406694356893069799957507188765227 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G016082F03AtanDown * q11EdgeS004G016082F03AtanH0) + (((-q11EdgeS004G016082F03AtanDown) * q11EdgeS004G016082F03AtanP6) / (13 : Rat))) = N3.frac (-17825936979323157774702387825110893852071040139582969851929355740337156849935239866884742675597828618703675332495698364337377176406694356893069799957507188765227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-31833045103 : Int) * 1099511627776 - (-127332180413 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G016082F03AtanUp - q11EdgeS004G016082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-17825936979323157774702387825110893852071040139582969851929355740337156849935239866884742675597828618703675332495698364337377176406694356893069799957507188765227 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-17825936979182538611253403955048309804855006963340524248593012114846706124688914996909606333239509430291180336654803960225013415078368902828596259145885347787307 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G016082F03AtanDown * q11EdgeS004G016082F03AtanH0) + (((-q11EdgeS004G016082F03AtanDown) * q11EdgeS004G016082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G016082F03AtanUp - q11EdgeS004G016082F03AtanDown)) = N3.frac (-17825936979182538611253403955048309804855006963340524248593012114846706124688914996909606333239509430291180336654803960225013415078368902828596259145885347787307) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G016082F03AtanSeries.lo = N3.frac (-17825936979339187627032818208638416048798016541703311684706395078659803114883349468983047363621539451554118651367701786467572848247775812991004386250680267394517) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_10814037849bb262
  have hBridge53 : q11EdgeS004G016082F03AtanSeries.hi = N3.frac (-17825936979182538611253403955048309804855006963340524248593012114846706124688914996909606333239509430291180336654803960225013415078368902828596259145885347787307) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_25069829e77b83ec
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-17825936979339187627032818208638416048798016541703311684706395078659803114883349468983047363621539451554118651367701786467572848247775812991004386250680267394517 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-17825936979339187627032818208638416048798016541703311684706395078659803114883349468983047363621539451554118651367701786467572848247775812991004386250680267394517 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G016082F03AtanDown * q11EdgeS004G016082F03AtanH0) - (((-q11EdgeS004G016082F03AtanDown) * q11EdgeS004G016082F03AtanP6) / (13 : Rat))) = q11EdgeS004G016082F03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-17825936979182538611253403955048309804855006963340524248593012114846706124688914996909606333239509430291180336654803960225013415078368902828596259145885347787307 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-17825936979182538611253403955048309804855006963340524248593012114846706124688914996909606333239509430291180336654803960225013415078368902828596259145885347787307 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G016082F03AtanDown * q11EdgeS004G016082F03AtanH0) + (((-q11EdgeS004G016082F03AtanDown) * q11EdgeS004G016082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G016082F03AtanUp - q11EdgeS004G016082F03AtanDown)) = q11EdgeS004G016082F03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_8ff25df78896367d : q11EdgeS004G016082F03AtanShifted.lo = N3.frac (1912193620105280696171452250695905195110327473692147957824411419296148627547119316056746884885632042515145255813653662726563509143329442915833178219301006323353075189985315899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G016082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5e6dccd84a99ec19 : q11EdgeS004G016082F03AtanShifted.hi = N3.frac (1912193620120219910504856702465799752925342246093710533506601806727107583537014953434719852327017067361298421032626159395523293223456793285543174161821353520670904045916910533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G016082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082F03AtanShifted_exact : atanS q11EdgeS004G016082F03AtanReduced = q11EdgeS004G016082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G016082F03AtanReduced q11EdgeS004G016082F03AtanRatio q11EdgeS004G016082F03AtanIndex q11EdgeS004G016082F03AtanSeries q11EdgeS004G016082F03AtanShifted
    q11EdgeS004G016082F03AtanIndex_exact q11EdgeS004G016082F03AtanRatio_exact q11EdgeS004G016082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G016082F03AtanSeries.lo = N3.frac (-17825936979339187627032818208638416048798016541703311684706395078659803114883349468983047363621539451554118651367701786467572848247775812991004386250680267394517) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_10814037849bb262
  have hBridge9 : q11EdgeS004G016082F03AtanSeries.hi = N3.frac (-17825936979182538611253403955048309804855006963340524248593012114846706124688914996909606333239509430291180336654803960225013415078368902828596259145885347787307) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_25069829e77b83ec
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-17825936979339187627032818208638416048798016541703311684706395078659803114883349468983047363621539451554118651367701786467572848247775812991004386250680267394517 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (1912193620105280696171452250695905195110327473692147957824411419296148627547119316056746884885632042515145255813653662726563509143329442915833178219301006323353075189985315899 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G016082F03AtanSeries.lo) = N3.frac (1912193620105280696171452250695905195110327473692147957824411419296148627547119316056746884885632042515145255813653662726563509143329442915833178219301006323353075189985315899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-17825936979182538611253403955048309804855006963340524248593012114846706124688914996909606333239509430291180336654803960225013415078368902828596259145885347787307 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (1912193620120219910504856702465799752925342246093710533506601806727107583537014953434719852327017067361298421032626159395523293223456793285543174161821353520670904045916910533 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G016082F03AtanSeries.hi) = N3.frac (1912193620120219910504856702465799752925342246093710533506601806727107583537014953434719852327017067361298421032626159395523293223456793285543174161821353520670904045916910533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G016082F03AtanShifted.lo = N3.frac (1912193620105280696171452250695905195110327473692147957824411419296148627547119316056746884885632042515145255813653662726563509143329442915833178219301006323353075189985315899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8ff25df78896367d
  have hBridge21 : q11EdgeS004G016082F03AtanShifted.hi = N3.frac (1912193620120219910504856702465799752925342246093710533506601806727107583537014953434719852327017067361298421032626159395523293223456793285543174161821353520670904045916910533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5e6dccd84a99ec19
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1912193620105280696171452250695905195110327473692147957824411419296148627547119316056746884885632042515145255813653662726563509143329442915833178219301006323353075189985315899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (1912193620105280696171452250695905195110327473692147957824411419296148627547119316056746884885632042515145255813653662726563509143329442915833178219301006323353075189985315899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G016082F03AtanSeries.lo) = q11EdgeS004G016082F03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1912193620120219910504856702465799752925342246093710533506601806727107583537014953434719852327017067361298421032626159395523293223456793285543174161821353520670904045916910533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (1912193620120219910504856702465799752925342246093710533506601806727107583537014953434719852327017067361298421032626159395523293223456793285543174161821353520670904045916910533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G016082F03AtanSeries.hi) = q11EdgeS004G016082F03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G016082F03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_6cf69973a1e055ad : q11EdgeS004G016082F03AtanPositive.lo = N3.frac (21249179358340277019468111925399598704004090567838216024381180519945509570647686699173886095372870284125378404965226935014705922236275302121560597816793590622814015686229101627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G016082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4ea2452930a8c576 : q11EdgeS004G016082F03AtanPositive.hi = N3.frac (21249179358355216233875241317135834117086477405186578201969170227858473453358719766389804236243779591633890020838609608063096551659665624190575689419868641585175436304792417221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G016082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082F03AtanPositive_exact : atanP q11EdgeS004G016082F03AtanMagnitude = q11EdgeS004G016082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G016082F03AtanMagnitude q11EdgeS004G016082F03AtanReduced q11EdgeS004G016082F03AtanShifted q11EdgeS004G016082F03AtanPositive
    q11EdgeS004G016082F03AtanReduced_exact q11EdgeS004G016082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082F03AtanMagnitude = N3.frac (10082885739567772) (1314972119140625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1314972119140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1314972119140624 rfl
  have hInt7 : (1 : Int) * 1314972119140625 < (10082885739567772 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8767913620427146 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G016082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G016082F03AtanShifted.lo = N3.frac (1912193620105280696171452250695905195110327473692147957824411419296148627547119316056746884885632042515145255813653662726563509143329442915833178219301006323353075189985315899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8ff25df78896367d
  have hBridge24 : q11EdgeS004G016082F03AtanShifted.hi = N3.frac (1912193620120219910504856702465799752925342246093710533506601806727107583537014953434719852327017067361298421032626159395523293223456793285543174161821353520670904045916910533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5e6dccd84a99ec19
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (1912193620120219910504856702465799752925342246093710533506601806727107583537014953434719852327017067361298421032626159395523293223456793285543174161821353520670904045916910533 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21249179358340277019468111925399598704004090567838216024381180519945509570647686699173886095372870284125378404965226935014705922236275302121560597816793590622814015686229101627 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G016082F03AtanShifted.hi) = N3.frac (21249179358340277019468111925399598704004090567838216024381180519945509570647686699173886095372870284125378404965226935014705922236275302121560597816793590622814015686229101627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (1912193620105280696171452250695905195110327473692147957824411419296148627547119316056746884885632042515145255813653662726563509143329442915833178219301006323353075189985315899 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21249179358355216233875241317135834117086477405186578201969170227858473453358719766389804236243779591633890020838609608063096551659665624190575689419868641585175436304792417221 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G016082F03AtanShifted.lo) = N3.frac (21249179358355216233875241317135834117086477405186578201969170227858473453358719766389804236243779591633890020838609608063096551659665624190575689419868641585175436304792417221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G016082F03AtanPositive.lo = N3.frac (21249179358340277019468111925399598704004090567838216024381180519945509570647686699173886095372870284125378404965226935014705922236275302121560597816793590622814015686229101627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6cf69973a1e055ad
  have hBridge46 : q11EdgeS004G016082F03AtanPositive.hi = N3.frac (21249179358355216233875241317135834117086477405186578201969170227858473453358719766389804236243779591633890020838609608063096551659665624190575689419868641585175436304792417221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4ea2452930a8c576
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (21249179358340277019468111925399598704004090567838216024381180519945509570647686699173886095372870284125378404965226935014705922236275302121560597816793590622814015686229101627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21249179358340277019468111925399598704004090567838216024381180519945509570647686699173886095372870284125378404965226935014705922236275302121560597816793590622814015686229101627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G016082F03AtanShifted.hi) = q11EdgeS004G016082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (21249179358355216233875241317135834117086477405186578201969170227858473453358719766389804236243779591633890020838609608063096551659665624190575689419868641585175436304792417221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21249179358355216233875241317135834117086477405186578201969170227858473453358719766389804236243779591633890020838609608063096551659665624190575689419868641585175436304792417221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G016082F03AtanShifted.lo) = q11EdgeS004G016082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G016082F03AtanValue_exact : atanI q11EdgeS004G016082F03AtanArgument = q11EdgeS004G016082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G016082F03AtanArgument q11EdgeS004G016082F03AtanMagnitude q11EdgeS004G016082F03AtanPositive q11EdgeS004G016082F03AtanValue
    q11EdgeS004G016082F03AtanMagnitude_exact q11EdgeS004G016082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082F03AtanArgument = N3.frac (10082885739567772) (1314972119140625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1314972119140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1314972119140624 rfl
  have hInt7 : (0 : Int) * 1314972119140625 ≤ (10082885739567772 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10082885739567772 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G016082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G016082F03AtanPositive.lo = N3.frac (21249179358340277019468111925399598704004090567838216024381180519945509570647686699173886095372870284125378404965226935014705922236275302121560597816793590622814015686229101627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6cf69973a1e055ad
  have hBridge10 : q11EdgeS004G016082F03AtanPositive.hi = N3.frac (21249179358355216233875241317135834117086477405186578201969170227858473453358719766389804236243779591633890020838609608063096551659665624190575689419868641585175436304792417221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4ea2452930a8c576
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1584519417435 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (21249179358340277019468111925399598704004090567838216024381180519945509570647686699173886095372870284125378404965226935014705922236275302121560597816793590622814015686229101627 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13545087998942282242292354403306621573263076591970091106974730840653394548247328379995949713722306479949884197298244978137187763768651709930533056558220508872957197164899991552 rfl
  have hInt13 : (21249179358340277019468111925399598704004090567838216024381180519945509570647686699173886095372870284125378404965226935014705922236275302121560597816793590622814015686229101627 : Int) * 1099511627776 < ((1584519417435 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1199899994325888811182058586053298807896787504430894237252755126935640137657528152475740417159728795936284871354349361723831368342289043078185295968123683127042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS004G016082F03AtanPositive.lo) = N3.frac (1584519417435) 1099511627776 := root129_rdn_cert (1584519417435 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1584519417438 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (21249179358355216233875241317135834117086477405186578201969170227858473453358719766389804236243779591633890020838609608063096551659665624190575689419868641585175436304792417221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 480951962883448422704490305137697939157597846530669633437465317780436745573790842393736435910781672124568814783041272832242806254449785519894922225693018013317128443444330495 rfl
  have hInt17 : (21249179358355216233875241317135834117086477405186578201969170227858473453358719766389804236243779591633890020838609608063096551659665624190575689419868641585175436304792417221 : Int) * 1099511627776 ≤ (1584519417438 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14264036030384722630769922684222222442002266249870315710790020649808597940331065690077953694971253603761600253869553067028776325856490967488823430300651173986682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS004G016082F03AtanPositive.hi) = N3.frac (1584519417438) 1099511627776 := root129_rup_cert (1584519417438 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G016082F03AtanValue.lo = N3.frac (1584519417435) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G016082F03AtanValue.hi = N3.frac (792259708719) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1584519417435 : Int) * 1099511627776 = (1584519417435 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G016082F03AtanPositive.lo) = q11EdgeS004G016082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1584519417438 : Int) * 549755813888 = (792259708719 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G016082F03AtanPositive.hi) = q11EdgeS004G016082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G016082F03 : EV := ⟨⟨((2841575880285 : Rat) / 549755813888), ((5683151760579 : Rat) / 1099511627776)⟩, ⟨((3811358697589 : Rat) / 2199023255552), ((3811358697591 : Rat) / 2199023255552)⟩, ⟨((1584519417435 : Rat) / 1099511627776), ((792259708719 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G016082F03AtU_exact : edge q11EdgeS004G016082F03U q11EdgeS004G016082Y = q11EdgeS004G016082F03 := by
  refine q11Edge082_exact q11EdgeS004G016082F03U q11EdgeS004G016082Y q11EdgeS004G016082F03LogArgument q11EdgeS004G016082F03AtanArgument q11EdgeS004G016082F03LogValue q11EdgeS004G016082F03AtanValue q11EdgeS004G016082F03
    q11EdgeS004G016082F03LogArgument_exact q11EdgeS004G016082F03AtanArgument_exact q11EdgeS004G016082F03LogValue_exact q11EdgeS004G016082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082F03U = N3.frac (15124328609351658) (2695360683038125) := rfl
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
  have hInt18 : (0 : Int) * 2695360683038125 ≤ (15124328609351658 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15124328609351658 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G016082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (8625154185722 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8625154185721 rfl
  have hInt22 : (0 : Int) * 8625154185722 ≤ (6311866171875 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6311866171875 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G016082F03LogValue.lo = N3.frac (3811358697589) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G016082F03LogValue.hi = N3.frac (3811358697591) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3811358697589 : Int) * (2199023255552 : Int) = (3811358697589 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082F03LogValue.lo) = N3.frac (3811358697589) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3811358697591 : Int) * (2199023255552 : Int) = (3811358697591 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082F03LogValue.hi) = N3.frac (3811358697591) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G016082F03AtanValue.lo = N3.frac (1584519417435) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G016082F03AtanValue.hi = N3.frac (792259708719) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3811358697589 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1612335442037 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082F03LogValue.lo) - (1 : Rat)) = N3.frac (1612335442037) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2695360683038125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2963580412050680011816960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (15124328609351658 : Int) * (1612335442037 : Int) * (2963580412050680011816960000 : Int) = (12192745526935925496704423673 : Int) * 2695360683038125 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G016082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082F03LogValue.lo) - (1 : Rat))) = N3.frac (12192745526935925496704423673) (2963580412050680011816960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (8625154185722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9483457318562176037814272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6311866171875 : Int) * (1584519417435 : Int) * (9483457318562176037814272 : Int) = (10001274509587058581640625 : Int) * 8625154185722 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G016082Y * q11EdgeS004G016082F03AtanValue.lo) = N3.frac (10001274509587058581640625) (9483457318562176037814272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2963580412050680011816960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9483457318562176037814272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5927160824101360023633920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((12192745526935925496704423673 : Int) * 9483457318562176037814272 + (10001274509587058581640625 : Int) * 2963580412050680011816960000) * (5927160824101360023633920000 : Int) = (30636287622363762606934237971 : Int) * 2963580412050680011816960000 * 9483457318562176037814272 := rfl
  have hBridge57 : ((q11EdgeS004G016082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082F03AtanValue.lo)) = N3.frac (30636287622363762606934237971) (5927160824101360023633920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3811358697591 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1612335442039 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082F03LogValue.hi) - (1 : Rat)) = N3.frac (1612335442039) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2695360683038125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2963580412050680011816960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (15124328609351658 : Int) * (1612335442039 : Int) * (2963580412050680011816960000 : Int) = (12192745526951049825313775331 : Int) * 2695360683038125 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G016082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082F03LogValue.hi) - (1 : Rat))) = N3.frac (12192745526951049825313775331) (2963580412050680011816960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (8625154185722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4741728659281088018907136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6311866171875 : Int) * (792259708719 : Int) * (4741728659281088018907136 : Int) = (5000637254802997090078125 : Int) * 8625154185722 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G016082Y * q11EdgeS004G016082F03AtanValue.hi) = N3.frac (5000637254802997090078125) (4741728659281088018907136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2963580412050680011816960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4741728659281088018907136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (46305943938291875184640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((12192745526951049825313775331 : Int) * 4741728659281088018907136 + (5000637254802997090078125 : Int) * 2963580412050680011816960000) * (46305943938291875184640000 : Int) = (239345997050045671978321929 : Int) * 2963580412050680011816960000 * 4741728659281088018907136 := rfl
  have hBridge77 : ((q11EdgeS004G016082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082F03AtanValue.hi)) = N3.frac (239345997050045671978321929) (46305943938291875184640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5927160824101360023633920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5683151760570 : Int) * 5927160824101360023633920000 ≤ (30636287622363762606934237971 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5725098299775999309823082496 rfl
  have hInt80 : (30636287622363762606934237971 : Int) * 1099511627776 < ((5683151760570 : Int)+1) * 5927160824101360023633920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 202062524325360713810837503 rfl
  have hBridge81 : (rdn ((q11EdgeS004G016082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082F03AtanValue.lo))) = N3.frac (5683151760570) 1099511627776 := root129_rdn_cert (5683151760570 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (46305943938291875184640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5683151760579 : Int)-1) * 46305943938291875184640000 < (239345997050045671978321929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35773486408649516624379903 rfl
  have hInt84 : (239345997050045671978321929 : Int) * 1099511627776 ≤ (5683151760579 : Int) * 46305943938291875184640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10532457529642358560260096 rfl
  have hBridge85 : (rup ((q11EdgeS004G016082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082F03AtanValue.hi))) = N3.frac (5683151760579) 1099511627776 := root129_rup_cert (5683151760579 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G016082F03.g.lo = N3.frac (2841575880285) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5683151760570 : Int) * 549755813888 = (2841575880285 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G016082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082F03AtanValue.lo))) = q11EdgeS004G016082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G016082F03.g.hi = N3.frac (5683151760579) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5683151760579 : Int) * 1099511627776 = (5683151760579 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G016082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082F03AtanValue.hi))) = q11EdgeS004G016082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G016082F03.l.lo = N3.frac (3811358697589) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3811358697589 : Int) * 2199023255552 = (3811358697589 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082F03LogValue.lo) = q11EdgeS004G016082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G016082F03.l.hi = N3.frac (3811358697591) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3811358697591 : Int) * 2199023255552 = (3811358697591 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082F03LogValue.hi) = q11EdgeS004G016082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G016082F03.a.lo = N3.frac (1584519417435) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1584519417435 : Int) * 1099511627776 = (1584519417435 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G016082F03AtanValue.lo = q11EdgeS004G016082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G016082F03.a.hi = N3.frac (792259708719) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (792259708719 : Int) * 549755813888 = (792259708719 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G016082F03AtanValue.hi = q11EdgeS004G016082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G016082F03_exact : edge (q11EdgeS004G016082X + frequencyEdge 3) q11EdgeS004G016082Y = q11EdgeS004G016082F03 := by
  rw [q11EdgeS004G016082F03U_exact]
  exact q11EdgeS004G016082F03AtU_exact

end Li2Lean.P0.Q11Data
end
