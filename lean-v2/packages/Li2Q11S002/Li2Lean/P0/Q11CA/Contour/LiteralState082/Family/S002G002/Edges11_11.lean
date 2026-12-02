/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G002.Coordinates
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
def q11EdgeS002G002082F02U : Rat := ((983166726654768038669 : Rat) / 200802930740815405000)
def q11EdgeS002G002082F02LogArgument : Rat := ((967458942220633387236105439850449079291561 : Rat) / 40321816994100708375080764285314025000000)
def q11EdgeS002G002082F02AtanArgument : Rat := ((983166726654768038669 : Rat) / 29019473110000000000)
theorem q11EdgeS002G002082F02U_exact : q11EdgeS002G002082X + frequencyEdge 2 = q11EdgeS002G002082F02U := by
  have hBridge1 : q11EdgeS002G002082X = N3.frac (481159399802729526169) (200802930740815405000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481159399802729526169 : Int) * 2 + (5 : Int) * 200802930740815405000) * (200802930740815405000 : Int) = (983166726654768038669 : Int) * 200802930740815405000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G002082X + frequencyEdge 2) = N3.frac (983166726654768038669) (200802930740815405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G002082F02U = N3.frac (983166726654768038669) (200802930740815405000) := rfl
  have hInt9 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (983166726654768038669 : Int) * 200802930740815405000 = (983166726654768038669 : Int) * 200802930740815405000 := rfl
  have hBridge12 : (q11EdgeS002G002082X + frequencyEdge 2) = q11EdgeS002G002082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G002082F02LogArgument_exact : q11EdgeS002G002082F02U ^ 2 + q11EdgeS002G002082Y ^ 2 = q11EdgeS002G002082F02LogArgument := by
  have hBridge1 : q11EdgeS002G002082F02U = N3.frac (983166726654768038669) (200802930740815405000) := rfl
  have hInt2 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (983166726654768038669 : Int) * (983166726654768038669 : Int) * (40321816994100708375080764285314025000000 : Int) = (966616812401051374164005439850449079291561 : Int) * 200802930740815405000 * 200802930740815405000 := rfl
  have hBridge6 : (q11EdgeS002G002082F02U * q11EdgeS002G002082F02U) = N3.frac (966616812401051374164005439850449079291561) (40321816994100708375080764285314025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082F02U ^ 2) = (q11EdgeS002G002082F02U * q11EdgeS002G002082F02U) := pow_two q11EdgeS002G002082F02U
  have hBridge8 : (q11EdgeS002G002082F02U ^ 2) = N3.frac (966616812401051374164005439850449079291561) (40321816994100708375080764285314025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082Y = N3.frac (5803894622000000) (40160586148163081) := rfl
  have hInt10 : (40160586148163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40160586148163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1612872679764028335003230571412561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5803894622000000 : Int) * (5803894622000000 : Int) * (1612872679764028335003230571412561 : Int) = (33685192783280522884000000000000 : Int) * 40160586148163081 * 40160586148163081 := rfl
  have hBridge14 : (q11EdgeS002G002082Y * q11EdgeS002G002082Y) = N3.frac (33685192783280522884000000000000) (1612872679764028335003230571412561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G002082Y ^ 2) = (q11EdgeS002G002082Y * q11EdgeS002G002082Y) := pow_two q11EdgeS002G002082Y
  have hBridge16 : (q11EdgeS002G002082Y ^ 2) = N3.frac (33685192783280522884000000000000) (1612872679764028335003230571412561) := hBridge15.trans hBridge14
  have hInt17 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1612872679764028335003230571412561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((966616812401051374164005439850449079291561 : Int) * 1612872679764028335003230571412561 + (33685192783280522884000000000000 : Int) * 40321816994100708375080764285314025000000) * (40321816994100708375080764285314025000000 : Int) = (967458942220633387236105439850449079291561 : Int) * 40321816994100708375080764285314025000000 * 1612872679764028335003230571412561 := rfl
  have hBridge21 : ((q11EdgeS002G002082F02U ^ 2) + (q11EdgeS002G002082Y ^ 2)) = N3.frac (967458942220633387236105439850449079291561) (40321816994100708375080764285314025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G002082F02LogArgument = N3.frac (967458942220633387236105439850449079291561) (40321816994100708375080764285314025000000) := rfl
  have hInt23 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (967458942220633387236105439850449079291561 : Int) * 40321816994100708375080764285314025000000 = (967458942220633387236105439850449079291561 : Int) * 40321816994100708375080764285314025000000 := rfl
  have hBridge26 : ((q11EdgeS002G002082F02U ^ 2) + (q11EdgeS002G002082Y ^ 2)) = q11EdgeS002G002082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G002082F02AtanArgument_exact : q11EdgeS002G002082F02U / q11EdgeS002G002082Y = q11EdgeS002G002082F02AtanArgument := by
  have hBridge1 : q11EdgeS002G002082F02U = N3.frac (983166726654768038669) (200802930740815405000) := rfl
  have hBridge2 : q11EdgeS002G002082Y = N3.frac (5803894622000000) (40160586148163081) := rfl
  have hInt3 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40160586148163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29019473110000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5803894622000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (983166726654768038669 : Int) * 40160586148163081 * (29019473110000000000 : Int) = (983166726654768038669 : Int) * 200802930740815405000 * (5803894622000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G002082F02U / q11EdgeS002G002082Y) = N3.frac (983166726654768038669) (29019473110000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G002082F02AtanArgument = N3.frac (983166726654768038669) (29019473110000000000) := rfl
  have hInt10 : (29019473110000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29019473110000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (983166726654768038669 : Int) * 29019473110000000000 = (983166726654768038669 : Int) * 29019473110000000000 := rfl
  have hBridge13 : (q11EdgeS002G002082F02U / q11EdgeS002G002082Y) = q11EdgeS002G002082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G002082F02LogK : Int := 5
def q11EdgeS002G002082F02LogDown : Rat := ((824408189277 : Rat) / 1099511627776)
def q11EdgeS002G002082F02LogUp : Rat := ((412204094639 : Rat) / 549755813888)
def q11EdgeS002G002082F02LogY : Rat := ((-275103438499 : Rat) / 1923919817053)
theorem q11EdgeS002G002082F02LogK_exact : logRed q11EdgeS002G002082F02LogArgument = q11EdgeS002G002082F02LogK := by
  have hBridge1 : q11EdgeS002G002082F02LogArgument = N3.frac (967458942220633387236105439850449079291561) (40321816994100708375080764285314025000000) := rfl
  have hInt2 : (40321816994100708375080764285314025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (10548613676712758395460013313457641886041 : Int) * 967458942220633387236105439850449079291561 + (-253097488911765249515835854545629084683767 : Int) * 40321816994100708375080764285314025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G002082F02LogArgument.num = (967458942220633387236105439850449079291561 : Int) ∧ q11EdgeS002G002082F02LogArgument.den = (40321816994100708375080764285314025000000 : Nat) := N3.canonical hInt2 (10548613676712758395460013313457641886041) (-253097488911765249515835854545629084683767) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 967458942220633387236105439850449079291561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (967458942220633387236105439850449079291561 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 967458942220633387236105439850449079291561 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40321816994100708375080764285314025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40321816994100708375080764285314025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40321816994100708375080764285314025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1290298143811222668002584457130048800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (967458942220633387236105439850449079291561 : Int) * 1 * (1290298143811222668002584457130048800000000 : Int) = (967458942220633387236105439850449079291561 : Int) * 40321816994100708375080764285314025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G002082F02LogArgument / pow2z (5 : Int)) = N3.frac (967458942220633387236105439850449079291561) (1290298143811222668002584457130048800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1290298143811222668002584457130048800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1290298143811222668002584457130048799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (967458942220633387236105439850449079291561 : Int) * 3 ≤ (4 : Int) * 1290298143811222668002584457130048800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2258815748582990510302021508968847962125317 rfl
  have hBridge42 : (q11EdgeS002G002082F02LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1290298143811222668002584457130048800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1290298143811222668002584457130048799999999 rfl
  have hInt45 : (2 : Int) * 1290298143811222668002584457130048800000000 ≤ (967458942220633387236105439850449079291561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 321780539039454825703147405291249637874683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G002082F02LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 134 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G002082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G002082F02LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 967458942220633387236105439850449079291561 : Int) - (Nat.log2 40321816994100708375080764285314025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G002082F02LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS002G002082F02LogDown_exact : rdn (q11EdgeS002G002082F02LogArgument / pow2z q11EdgeS002G002082F02LogK) = q11EdgeS002G002082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G002082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G002082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G002082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082F02LogArgument = N3.frac (967458942220633387236105439850449079291561) (40321816994100708375080764285314025000000) := rfl
  have hInt10 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1290298143811222668002584457130048800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (967458942220633387236105439850449079291561 : Int) * 1 * (1290298143811222668002584457130048800000000 : Int) = (967458942220633387236105439850449079291561 : Int) * 40321816994100708375080764285314025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082F02LogArgument / pow2z q11EdgeS002G002082F02LogK) = N3.frac (967458942220633387236105439850449079291561) (1290298143811222668002584457130048800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1290298143811222668002584457130048800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (824408189277 : Int) * 1290298143811222668002584457130048800000000 ≤ (967458942220633387236105439850449079291561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 571524294235255149888161861818010409998336 rfl
  have hInt18 : (967458942220633387236105439850449079291561 : Int) * 1099511627776 < ((824408189277 : Int)+1) * 1290298143811222668002584457130048800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 718773849575967518114422595312038390001663 rfl
  have hBridge19 : (rdn (q11EdgeS002G002082F02LogArgument / pow2z q11EdgeS002G002082F02LogK)) = N3.frac (824408189277) 1099511627776 := root129_rdn_cert (824408189277 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G002082F02LogDown = N3.frac (824408189277) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (824408189277 : Int) * 1099511627776 = (824408189277 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G002082F02LogArgument / pow2z q11EdgeS002G002082F02LogK)) = q11EdgeS002G002082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G002082F02LogUp_exact : rup (q11EdgeS002G002082F02LogArgument / pow2z q11EdgeS002G002082F02LogK) = q11EdgeS002G002082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G002082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G002082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G002082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082F02LogArgument = N3.frac (967458942220633387236105439850449079291561) (40321816994100708375080764285314025000000) := rfl
  have hInt10 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1290298143811222668002584457130048800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (967458942220633387236105439850449079291561 : Int) * 1 * (1290298143811222668002584457130048800000000 : Int) = (967458942220633387236105439850449079291561 : Int) * 40321816994100708375080764285314025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082F02LogArgument / pow2z q11EdgeS002G002082F02LogK) = N3.frac (967458942220633387236105439850449079291561) (1290298143811222668002584457130048800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1290298143811222668002584457130048800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((824408189278 : Int)-1) * 1290298143811222668002584457130048800000000 < (967458942220633387236105439850449079291561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 571524294235255149888161861818010409998335 rfl
  have hInt18 : (967458942220633387236105439850449079291561 : Int) * 1099511627776 ≤ (824408189278 : Int) * 1290298143811222668002584457130048800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 718773849575967518114422595312038390001664 rfl
  have hBridge19 : (rup (q11EdgeS002G002082F02LogArgument / pow2z q11EdgeS002G002082F02LogK)) = N3.frac (824408189278) 1099511627776 := root129_rup_cert (824408189278 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G002082F02LogUp = N3.frac (412204094639) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (824408189278 : Int) * 549755813888 = (412204094639 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G002082F02LogArgument / pow2z q11EdgeS002G002082F02LogK)) = q11EdgeS002G002082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G002082F02LogY_exact : logCoordinate q11EdgeS002G002082F02LogDown = q11EdgeS002G002082F02LogY := by
  have hBridge1 : q11EdgeS002G002082F02LogDown = N3.frac (824408189277) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((824408189277 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-275103438499 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G002082F02LogDown - (1 : Rat)) = N3.frac (-275103438499) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((824408189277 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1923919817053 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G002082F02LogDown + (1 : Rat)) = N3.frac (1923919817053) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1923919817053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1923919817053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-275103438499 : Int) * 1099511627776 * (1923919817053 : Int) = (-275103438499 : Int) * 1099511627776 * (1923919817053 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G002082F02LogDown - (1 : Rat)) / (q11EdgeS002G002082F02LogDown + (1 : Rat))) = N3.frac (-275103438499) (1923919817053) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G002082F02LogDown = ((q11EdgeS002G002082F02LogDown - (1 : Rat)) / (q11EdgeS002G002082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G002082F02LogDown = N3.frac (-275103438499) (1923919817053) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G002082F02LogY = N3.frac (-275103438499) (1923919817053) := rfl
  have hInt23 : (1923919817053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1923919817053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-275103438499 : Int) * 1923919817053 = (-275103438499 : Int) * 1923919817053 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G002082F02LogDown = q11EdgeS002G002082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G002082F02LogH0 : Rat := ((2424149536784339993327868681632856818090806864515396116906045268009484209156922575895834840369064851389942943868156584594504012 : Rat) / 2407536718113680093349172360633569717665715263793939582483108203207804021095432741909042786174314582929938118702921389581364785)
def q11EdgeS002G002082F02LogH1 : Rat := ((219508472426127420636595123585567026258205954306386228236234732134568386141568991930203687585339468227 : Rat) / 650427632428955858445262172875932796966685496372409775233143966460482713037726658642141773535155245865)
def q11EdgeS002G002082F02LogH2 : Rat := ((35665879815894808891313443440534481801835497784405859499936337445007562930272 : Rat) / 175721558821584239470719259735060918965288671748086395583905314980307883301985)
def q11EdgeS002G002082F02LogH3 : Rat := ((1378316449939341941783870416036654592266953114578975 : Rat) / 9494696933270344357890851864263547244964803177051333)
def q11EdgeS002G002082F02LogH4 : Rat := ((41397279203807496564009908 : Rat) / 366445278782475649970876091)
def q11EdgeS002G002082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G002082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G002082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G002082F02LogP1 : Rat := ((75681901873973075373001 : Rat) / 3701467462449248989604809)
def q11EdgeS002G002082F02LogP2 : Rat := ((5727750271261689297918935986743287035279746001 : Rat) / 13700861375570482478918978159110457784941995926481)
def q11EdgeS002G002082F02LogP3 : Rat := ((433487033988249834080979723701727716693876091975133806159303613119001 : Rat) / 50713292589201800713050291409829991043373354039851773617288691192008047129)
def q11EdgeS002G002082F02LogP4 : Rat := ((32807123169938355335214451956846335082070850991272833006524598565331938348351051895075492001 : Rat) / 187713602432599093346396009488003693208278642531719992852278200998696309678997592681714797557043361)
def q11EdgeS002G002082F02LogP5 : Rat := ((2482905476514623115554383689037507443449197588220741252246352539955750245768432166255134113242969710166926666865001 : Rat) / 694815791663399738340309483588331808850134275265206228710853738299510539998681887996837744927652116285696426754089867123049)
def q11EdgeS002G002082F02LogP6 : Rat := ((187911008635930066853650098882327402784740111482524041972983641149049729189301302114013796392958984484539776576125593248380347515387238001 : Rat) / 2571838045237990280132217241404630899113410050007151724948937784570429403569478959205463841444413238590212650696937822258692618320526440292285142641)
theorem q11EdgeS002G002082F02LogH6_exact : hsum (q11EdgeS002G002082F02LogY ^ 2) 6 0 = q11EdgeS002G002082F02LogH6 := by
  have hBridge1 : q11EdgeS002G002082F02LogY = N3.frac (-275103438499) (1923919817053) := rfl
  have hInt2 : (1923919817053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1923919817053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3701467462449248989604809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-275103438499 : Int) * (-275103438499 : Int) * (3701467462449248989604809 : Int) = (75681901873973075373001 : Int) * 1923919817053 * 1923919817053 := rfl
  have hBridge6 : (q11EdgeS002G002082F02LogY * q11EdgeS002G002082F02LogY) = N3.frac (75681901873973075373001) (3701467462449248989604809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082F02LogY ^ 2) = (q11EdgeS002G002082F02LogY * q11EdgeS002G002082F02LogY) := pow_two q11EdgeS002G002082F02LogY
  have hBridge8 : (q11EdgeS002G002082F02LogY ^ 2) = N3.frac (75681901873973075373001) (3701467462449248989604809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G002082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G002082F02LogH5_exact : hsum (q11EdgeS002G002082F02LogY ^ 2) 5 1 = q11EdgeS002G002082F02LogH5 := by
  have hBridge1 : q11EdgeS002G002082F02LogY = N3.frac (-275103438499) (1923919817053) := rfl
  have hInt2 : (1923919817053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1923919817053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3701467462449248989604809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-275103438499 : Int) * (-275103438499 : Int) * (3701467462449248989604809 : Int) = (75681901873973075373001 : Int) * 1923919817053 * 1923919817053 := rfl
  have hBridge6 : (q11EdgeS002G002082F02LogY * q11EdgeS002G002082F02LogY) = N3.frac (75681901873973075373001) (3701467462449248989604809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082F02LogY ^ 2) = (q11EdgeS002G002082F02LogY * q11EdgeS002G002082F02LogY) := pow_two q11EdgeS002G002082F02LogY
  have hBridge8 : (q11EdgeS002G002082F02LogY ^ 2) = N3.frac (75681901873973075373001) (3701467462449248989604809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3701467462449248989604809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75681901873973075373001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3701467462449248989604809 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G002082F02LogY ^ 2) * q11EdgeS002G002082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G002082F02LogY ^ 2) * q11EdgeS002G002082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G002082F02LogY ^ 2) * q11EdgeS002G002082F02LogH6)) = q11EdgeS002G002082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082F02LogY ^ 2) 5 0 q11EdgeS002G002082F02LogH6 q11EdgeS002G002082F02LogH5 q11EdgeS002G002082F02LogH6_exact hBridge32
theorem q11EdgeS002G002082F02LogH4_exact : hsum (q11EdgeS002G002082F02LogY ^ 2) 4 2 = q11EdgeS002G002082F02LogH4 := by
  have hBridge1 : q11EdgeS002G002082F02LogY = N3.frac (-275103438499) (1923919817053) := rfl
  have hInt2 : (1923919817053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1923919817053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3701467462449248989604809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-275103438499 : Int) * (-275103438499 : Int) * (3701467462449248989604809 : Int) = (75681901873973075373001 : Int) * 1923919817053 * 1923919817053 := rfl
  have hBridge6 : (q11EdgeS002G002082F02LogY * q11EdgeS002G002082F02LogY) = N3.frac (75681901873973075373001) (3701467462449248989604809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082F02LogY ^ 2) = (q11EdgeS002G002082F02LogY * q11EdgeS002G002082F02LogY) := pow_two q11EdgeS002G002082F02LogY
  have hBridge8 : (q11EdgeS002G002082F02LogY ^ 2) = N3.frac (75681901873973075373001) (3701467462449248989604809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082F02LogH4 = N3.frac (41397279203807496564009908) (366445278782475649970876091) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3701467462449248989604809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40716142086941738885652899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75681901873973075373001 : Int) * (1 : Int) * (40716142086941738885652899 : Int) = (75681901873973075373001 : Int) * 3701467462449248989604809 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G002082F02LogY ^ 2) * q11EdgeS002G002082F02LogH5) = N3.frac (75681901873973075373001) (40716142086941738885652899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40716142086941738885652899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (366445278782475649970876091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40716142086941738885652899 + (75681901873973075373001 : Int) * 9) * (366445278782475649970876091 : Int) = (41397279203807496564009908 : Int) * 9 * 40716142086941738885652899 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G002082F02LogY ^ 2) * q11EdgeS002G002082F02LogH5)) = N3.frac (41397279203807496564009908) (366445278782475649970876091) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (366445278782475649970876091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (366445278782475649970876091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41397279203807496564009908 : Int) * 366445278782475649970876091 = (41397279203807496564009908 : Int) * 366445278782475649970876091 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G002082F02LogY ^ 2) * q11EdgeS002G002082F02LogH5)) = q11EdgeS002G002082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082F02LogY ^ 2) 4 1 q11EdgeS002G002082F02LogH5 q11EdgeS002G002082F02LogH4 q11EdgeS002G002082F02LogH5_exact hBridge32
theorem q11EdgeS002G002082F02LogH3_exact : hsum (q11EdgeS002G002082F02LogY ^ 2) 3 3 = q11EdgeS002G002082F02LogH3 := by
  have hBridge1 : q11EdgeS002G002082F02LogY = N3.frac (-275103438499) (1923919817053) := rfl
  have hInt2 : (1923919817053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1923919817053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3701467462449248989604809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-275103438499 : Int) * (-275103438499 : Int) * (3701467462449248989604809 : Int) = (75681901873973075373001 : Int) * 1923919817053 * 1923919817053 := rfl
  have hBridge6 : (q11EdgeS002G002082F02LogY * q11EdgeS002G002082F02LogY) = N3.frac (75681901873973075373001) (3701467462449248989604809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082F02LogY ^ 2) = (q11EdgeS002G002082F02LogY * q11EdgeS002G002082F02LogY) := pow_two q11EdgeS002G002082F02LogY
  have hBridge8 : (q11EdgeS002G002082F02LogY ^ 2) = N3.frac (75681901873973075373001) (3701467462449248989604809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082F02LogH3 = N3.frac (1378316449939341941783870416036654592266953114578975) (9494696933270344357890851864263547244964803177051333) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082F02LogH4 = N3.frac (41397279203807496564009908) (366445278782475649970876091) := rfl
  have hInt19 : (3701467462449248989604809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (366445278782475649970876091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1356385276181477765412978837751935320709257596721619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75681901873973075373001 : Int) * (41397279203807496564009908 : Int) * (1356385276181477765412978837751935320709257596721619 : Int) = (3133024822552025195841654040674181651099359693908 : Int) * 3701467462449248989604809 * 366445278782475649970876091 := rfl
  have hBridge23 : ((q11EdgeS002G002082F02LogY ^ 2) * q11EdgeS002G002082F02LogH4) = N3.frac (3133024822552025195841654040674181651099359693908) (1356385276181477765412978837751935320709257596721619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1356385276181477765412978837751935320709257596721619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9494696933270344357890851864263547244964803177051333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1356385276181477765412978837751935320709257596721619 + (3133024822552025195841654040674181651099359693908 : Int) * 7) * (9494696933270344357890851864263547244964803177051333 : Int) = (1378316449939341941783870416036654592266953114578975 : Int) * 7 * 1356385276181477765412978837751935320709257596721619 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G002082F02LogY ^ 2) * q11EdgeS002G002082F02LogH4)) = N3.frac (1378316449939341941783870416036654592266953114578975) (9494696933270344357890851864263547244964803177051333) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9494696933270344357890851864263547244964803177051333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9494696933270344357890851864263547244964803177051333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1378316449939341941783870416036654592266953114578975 : Int) * 9494696933270344357890851864263547244964803177051333 = (1378316449939341941783870416036654592266953114578975 : Int) * 9494696933270344357890851864263547244964803177051333 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G002082F02LogY ^ 2) * q11EdgeS002G002082F02LogH4)) = q11EdgeS002G002082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082F02LogY ^ 2) 3 2 q11EdgeS002G002082F02LogH4 q11EdgeS002G002082F02LogH3 q11EdgeS002G002082F02LogH4_exact hBridge32
theorem q11EdgeS002G002082F02LogH2_exact : hsum (q11EdgeS002G002082F02LogY ^ 2) 2 4 = q11EdgeS002G002082F02LogH2 := by
  have hBridge1 : q11EdgeS002G002082F02LogY = N3.frac (-275103438499) (1923919817053) := rfl
  have hInt2 : (1923919817053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1923919817053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3701467462449248989604809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-275103438499 : Int) * (-275103438499 : Int) * (3701467462449248989604809 : Int) = (75681901873973075373001 : Int) * 1923919817053 * 1923919817053 := rfl
  have hBridge6 : (q11EdgeS002G002082F02LogY * q11EdgeS002G002082F02LogY) = N3.frac (75681901873973075373001) (3701467462449248989604809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082F02LogY ^ 2) = (q11EdgeS002G002082F02LogY * q11EdgeS002G002082F02LogY) := pow_two q11EdgeS002G002082F02LogY
  have hBridge8 : (q11EdgeS002G002082F02LogY ^ 2) = N3.frac (75681901873973075373001) (3701467462449248989604809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082F02LogH2 = N3.frac (35665879815894808891313443440534481801835497784405859499936337445007562930272) (175721558821584239470719259735060918965288671748086395583905314980307883301985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082F02LogH3 = N3.frac (1378316449939341941783870416036654592266953114578975) (9494696933270344357890851864263547244964803177051333) := rfl
  have hInt19 : (3701467462449248989604809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9494696933270344357890851864263547244964803177051333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (35144311764316847894143851947012183793057734349617279116781062996061576660397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75681901873973075373001 : Int) * (1378316449939341941783870416036654592266953114578975 : Int) * (35144311764316847894143851947012183793057734349617279116781062996061576660397 : Int) = (104313610315592199433918298704459601755552686957716076631054889789197253975 : Int) * 3701467462449248989604809 * 9494696933270344357890851864263547244964803177051333 := rfl
  have hBridge23 : ((q11EdgeS002G002082F02LogY ^ 2) * q11EdgeS002G002082F02LogH3) = N3.frac (104313610315592199433918298704459601755552686957716076631054889789197253975) (35144311764316847894143851947012183793057734349617279116781062996061576660397) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (35144311764316847894143851947012183793057734349617279116781062996061576660397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (175721558821584239470719259735060918965288671748086395583905314980307883301985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 35144311764316847894143851947012183793057734349617279116781062996061576660397 + (104313610315592199433918298704459601755552686957716076631054889789197253975 : Int) * 5) * (175721558821584239470719259735060918965288671748086395583905314980307883301985 : Int) = (35665879815894808891313443440534481801835497784405859499936337445007562930272 : Int) * 5 * 35144311764316847894143851947012183793057734349617279116781062996061576660397 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G002082F02LogY ^ 2) * q11EdgeS002G002082F02LogH3)) = N3.frac (35665879815894808891313443440534481801835497784405859499936337445007562930272) (175721558821584239470719259735060918965288671748086395583905314980307883301985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (175721558821584239470719259735060918965288671748086395583905314980307883301985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (175721558821584239470719259735060918965288671748086395583905314980307883301985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35665879815894808891313443440534481801835497784405859499936337445007562930272 : Int) * 175721558821584239470719259735060918965288671748086395583905314980307883301985 = (35665879815894808891313443440534481801835497784405859499936337445007562930272 : Int) * 175721558821584239470719259735060918965288671748086395583905314980307883301985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G002082F02LogY ^ 2) * q11EdgeS002G002082F02LogH3)) = q11EdgeS002G002082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082F02LogY ^ 2) 2 3 q11EdgeS002G002082F02LogH3 q11EdgeS002G002082F02LogH2 q11EdgeS002G002082F02LogH3_exact hBridge32
theorem q11EdgeS002G002082F02LogH1_exact : hsum (q11EdgeS002G002082F02LogY ^ 2) 1 5 = q11EdgeS002G002082F02LogH1 := by
  have hBridge1 : q11EdgeS002G002082F02LogY = N3.frac (-275103438499) (1923919817053) := rfl
  have hInt2 : (1923919817053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1923919817053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3701467462449248989604809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-275103438499 : Int) * (-275103438499 : Int) * (3701467462449248989604809 : Int) = (75681901873973075373001 : Int) * 1923919817053 * 1923919817053 := rfl
  have hBridge6 : (q11EdgeS002G002082F02LogY * q11EdgeS002G002082F02LogY) = N3.frac (75681901873973075373001) (3701467462449248989604809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082F02LogY ^ 2) = (q11EdgeS002G002082F02LogY * q11EdgeS002G002082F02LogY) := pow_two q11EdgeS002G002082F02LogY
  have hBridge8 : (q11EdgeS002G002082F02LogY ^ 2) = N3.frac (75681901873973075373001) (3701467462449248989604809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082F02LogH1 = N3.frac (219508472426127420636595123585567026258205954306386228236234732134568386141568991930203687585339468227) (650427632428955858445262172875932796966685496372409775233143966460482713037726658642141773535155245865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082F02LogH2 = N3.frac (35665879815894808891313443440534481801835497784405859499936337445007562930272) (175721558821584239470719259735060918965288671748086395583905314980307883301985) := rfl
  have hInt19 : (3701467462449248989604809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (175721558821584239470719259735060918965288671748086395583905314980307883301985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (650427632428955858445262172875932796966685496372409775233143966460482713037726658642141773535155245865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75681901873973075373001 : Int) * (35665879815894808891313443440534481801835497784405859499936337445007562930272 : Int) * (650427632428955858445262172875932796966685496372409775233143966460482713037726658642141773535155245865 : Int) = (2699261616475467821507732626922760602644122182249636491853409981074148462326772382823096406954386272 : Int) * 3701467462449248989604809 * 175721558821584239470719259735060918965288671748086395583905314980307883301985 := rfl
  have hBridge23 : ((q11EdgeS002G002082F02LogY ^ 2) * q11EdgeS002G002082F02LogH2) = N3.frac (2699261616475467821507732626922760602644122182249636491853409981074148462326772382823096406954386272) (650427632428955858445262172875932796966685496372409775233143966460482713037726658642141773535155245865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (650427632428955858445262172875932796966685496372409775233143966460482713037726658642141773535155245865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (650427632428955858445262172875932796966685496372409775233143966460482713037726658642141773535155245865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 650427632428955858445262172875932796966685496372409775233143966460482713037726658642141773535155245865 + (2699261616475467821507732626922760602644122182249636491853409981074148462326772382823096406954386272 : Int) * 3) * (650427632428955858445262172875932796966685496372409775233143966460482713037726658642141773535155245865 : Int) = (219508472426127420636595123585567026258205954306386228236234732134568386141568991930203687585339468227 : Int) * 3 * 650427632428955858445262172875932796966685496372409775233143966460482713037726658642141773535155245865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G002082F02LogY ^ 2) * q11EdgeS002G002082F02LogH2)) = N3.frac (219508472426127420636595123585567026258205954306386228236234732134568386141568991930203687585339468227) (650427632428955858445262172875932796966685496372409775233143966460482713037726658642141773535155245865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (650427632428955858445262172875932796966685496372409775233143966460482713037726658642141773535155245865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (650427632428955858445262172875932796966685496372409775233143966460482713037726658642141773535155245865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (219508472426127420636595123585567026258205954306386228236234732134568386141568991930203687585339468227 : Int) * 650427632428955858445262172875932796966685496372409775233143966460482713037726658642141773535155245865 = (219508472426127420636595123585567026258205954306386228236234732134568386141568991930203687585339468227 : Int) * 650427632428955858445262172875932796966685496372409775233143966460482713037726658642141773535155245865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G002082F02LogY ^ 2) * q11EdgeS002G002082F02LogH2)) = q11EdgeS002G002082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082F02LogY ^ 2) 1 4 q11EdgeS002G002082F02LogH2 q11EdgeS002G002082F02LogH1 q11EdgeS002G002082F02LogH2_exact hBridge32
theorem q11EdgeS002G002082F02LogH0_exact : hsum (q11EdgeS002G002082F02LogY ^ 2) 0 6 = q11EdgeS002G002082F02LogH0 := by
  have hBridge1 : q11EdgeS002G002082F02LogY = N3.frac (-275103438499) (1923919817053) := rfl
  have hInt2 : (1923919817053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1923919817053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3701467462449248989604809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-275103438499 : Int) * (-275103438499 : Int) * (3701467462449248989604809 : Int) = (75681901873973075373001 : Int) * 1923919817053 * 1923919817053 := rfl
  have hBridge6 : (q11EdgeS002G002082F02LogY * q11EdgeS002G002082F02LogY) = N3.frac (75681901873973075373001) (3701467462449248989604809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082F02LogY ^ 2) = (q11EdgeS002G002082F02LogY * q11EdgeS002G002082F02LogY) := pow_two q11EdgeS002G002082F02LogY
  have hBridge8 : (q11EdgeS002G002082F02LogY ^ 2) = N3.frac (75681901873973075373001) (3701467462449248989604809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082F02LogH0 = N3.frac (2424149536784339993327868681632856818090806864515396116906045268009484209156922575895834840369064851389942943868156584594504012) (2407536718113680093349172360633569717665715263793939582483108203207804021095432741909042786174314582929938118702921389581364785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082F02LogH1 = N3.frac (219508472426127420636595123585567026258205954306386228236234732134568386141568991930203687585339468227) (650427632428955858445262172875932796966685496372409775233143966460482713037726658642141773535155245865) := rfl
  have hInt19 : (3701467462449248989604809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (650427632428955858445262172875932796966685496372409775233143966460482713037726658642141773535155245865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2407536718113680093349172360633569717665715263793939582483108203207804021095432741909042786174314582929938118702921389581364785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75681901873973075373001 : Int) * (219508472426127420636595123585567026258205954306386228236234732134568386141568991930203687585339468227 : Int) * (2407536718113680093349172360633569717665715263793939582483108203207804021095432741909042786174314582929938118702921389581364785 : Int) = (16612818670659899978696320999287100425091600721456534422937064801680188061489833986792054194750268460004825165235195013139227 : Int) * 3701467462449248989604809 * 650427632428955858445262172875932796966685496372409775233143966460482713037726658642141773535155245865 := rfl
  have hBridge23 : ((q11EdgeS002G002082F02LogY ^ 2) * q11EdgeS002G002082F02LogH1) = N3.frac (16612818670659899978696320999287100425091600721456534422937064801680188061489833986792054194750268460004825165235195013139227) (2407536718113680093349172360633569717665715263793939582483108203207804021095432741909042786174314582929938118702921389581364785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2407536718113680093349172360633569717665715263793939582483108203207804021095432741909042786174314582929938118702921389581364785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2407536718113680093349172360633569717665715263793939582483108203207804021095432741909042786174314582929938118702921389581364785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2407536718113680093349172360633569717665715263793939582483108203207804021095432741909042786174314582929938118702921389581364785 + (16612818670659899978696320999287100425091600721456534422937064801680188061489833986792054194750268460004825165235195013139227 : Int) * 1) * (2407536718113680093349172360633569717665715263793939582483108203207804021095432741909042786174314582929938118702921389581364785 : Int) = (2424149536784339993327868681632856818090806864515396116906045268009484209156922575895834840369064851389942943868156584594504012 : Int) * 1 * 2407536718113680093349172360633569717665715263793939582483108203207804021095432741909042786174314582929938118702921389581364785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G002082F02LogY ^ 2) * q11EdgeS002G002082F02LogH1)) = N3.frac (2424149536784339993327868681632856818090806864515396116906045268009484209156922575895834840369064851389942943868156584594504012) (2407536718113680093349172360633569717665715263793939582483108203207804021095432741909042786174314582929938118702921389581364785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2407536718113680093349172360633569717665715263793939582483108203207804021095432741909042786174314582929938118702921389581364785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2407536718113680093349172360633569717665715263793939582483108203207804021095432741909042786174314582929938118702921389581364785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2424149536784339993327868681632856818090806864515396116906045268009484209156922575895834840369064851389942943868156584594504012 : Int) * 2407536718113680093349172360633569717665715263793939582483108203207804021095432741909042786174314582929938118702921389581364785 = (2424149536784339993327868681632856818090806864515396116906045268009484209156922575895834840369064851389942943868156584594504012 : Int) * 2407536718113680093349172360633569717665715263793939582483108203207804021095432741909042786174314582929938118702921389581364785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G002082F02LogY ^ 2) * q11EdgeS002G002082F02LogH1)) = q11EdgeS002G002082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082F02LogY ^ 2) 0 5 q11EdgeS002G002082F02LogH1 q11EdgeS002G002082F02LogH0 q11EdgeS002G002082F02LogH1_exact hBridge32
theorem q11EdgeS002G002082F02LogP0_exact : (q11EdgeS002G002082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G002082F02LogP0 := by
  have hBridge1 : q11EdgeS002G002082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G002082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G002082F02LogP1_exact : (q11EdgeS002G002082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G002082F02LogP1 := by
  have hBridge1 : q11EdgeS002G002082F02LogP1 = N3.frac (75681901873973075373001) (3701467462449248989604809) := rfl
  have hBridge2 : q11EdgeS002G002082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G002082F02LogY = N3.frac (-275103438499) (1923919817053) := rfl
  have hInt4 : (1923919817053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1923919817053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3701467462449248989604809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-275103438499 : Int) * (-275103438499 : Int) * (3701467462449248989604809 : Int) = (75681901873973075373001 : Int) * 1923919817053 * 1923919817053 := rfl
  have hBridge8 : (q11EdgeS002G002082F02LogY * q11EdgeS002G002082F02LogY) = N3.frac (75681901873973075373001) (3701467462449248989604809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082F02LogY ^ 2) = (q11EdgeS002G002082F02LogY * q11EdgeS002G002082F02LogY) := pow_two q11EdgeS002G002082F02LogY
  have hBridge10 : (q11EdgeS002G002082F02LogY ^ 2) = N3.frac (75681901873973075373001) (3701467462449248989604809) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3701467462449248989604809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3701467462449248989604809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (75681901873973075373001 : Int) * (3701467462449248989604809 : Int) = (75681901873973075373001 : Int) * 1 * 3701467462449248989604809 := rfl
  have hBridge15 : (q11EdgeS002G002082F02LogP0 * (q11EdgeS002G002082F02LogY ^ 2)) = N3.frac (75681901873973075373001) (3701467462449248989604809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3701467462449248989604809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3701467462449248989604809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (75681901873973075373001 : Int) * 3701467462449248989604809 = (75681901873973075373001 : Int) * 3701467462449248989604809 := rfl
  have hBridge19 : (q11EdgeS002G002082F02LogP0 * (q11EdgeS002G002082F02LogY ^ 2)) = q11EdgeS002G002082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082F02LogY ^ 2) 0 q11EdgeS002G002082F02LogP0 q11EdgeS002G002082F02LogP1 q11EdgeS002G002082F02LogP0_exact hBridge19
theorem q11EdgeS002G002082F02LogP2_exact : (q11EdgeS002G002082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G002082F02LogP2 := by
  have hBridge1 : q11EdgeS002G002082F02LogP2 = N3.frac (5727750271261689297918935986743287035279746001) (13700861375570482478918978159110457784941995926481) := rfl
  have hBridge2 : q11EdgeS002G002082F02LogP1 = N3.frac (75681901873973075373001) (3701467462449248989604809) := rfl
  have hBridge3 : q11EdgeS002G002082F02LogY = N3.frac (-275103438499) (1923919817053) := rfl
  have hInt4 : (1923919817053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1923919817053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3701467462449248989604809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-275103438499 : Int) * (-275103438499 : Int) * (3701467462449248989604809 : Int) = (75681901873973075373001 : Int) * 1923919817053 * 1923919817053 := rfl
  have hBridge8 : (q11EdgeS002G002082F02LogY * q11EdgeS002G002082F02LogY) = N3.frac (75681901873973075373001) (3701467462449248989604809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082F02LogY ^ 2) = (q11EdgeS002G002082F02LogY * q11EdgeS002G002082F02LogY) := pow_two q11EdgeS002G002082F02LogY
  have hBridge10 : (q11EdgeS002G002082F02LogY ^ 2) = N3.frac (75681901873973075373001) (3701467462449248989604809) := hBridge9.trans hBridge8
  have hInt11 : (3701467462449248989604809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3701467462449248989604809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13700861375570482478918978159110457784941995926481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (75681901873973075373001 : Int) * (75681901873973075373001 : Int) * (13700861375570482478918978159110457784941995926481 : Int) = (5727750271261689297918935986743287035279746001 : Int) * 3701467462449248989604809 * 3701467462449248989604809 := rfl
  have hBridge15 : (q11EdgeS002G002082F02LogP1 * (q11EdgeS002G002082F02LogY ^ 2)) = N3.frac (5727750271261689297918935986743287035279746001) (13700861375570482478918978159110457784941995926481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13700861375570482478918978159110457784941995926481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13700861375570482478918978159110457784941995926481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5727750271261689297918935986743287035279746001 : Int) * 13700861375570482478918978159110457784941995926481 = (5727750271261689297918935986743287035279746001 : Int) * 13700861375570482478918978159110457784941995926481 := rfl
  have hBridge19 : (q11EdgeS002G002082F02LogP1 * (q11EdgeS002G002082F02LogY ^ 2)) = q11EdgeS002G002082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082F02LogY ^ 2) 1 q11EdgeS002G002082F02LogP1 q11EdgeS002G002082F02LogP2 q11EdgeS002G002082F02LogP1_exact hBridge19
theorem q11EdgeS002G002082F02LogP3_exact : (q11EdgeS002G002082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G002082F02LogP3 := by
  have hBridge1 : q11EdgeS002G002082F02LogP3 = N3.frac (433487033988249834080979723701727716693876091975133806159303613119001) (50713292589201800713050291409829991043373354039851773617288691192008047129) := rfl
  have hBridge2 : q11EdgeS002G002082F02LogP2 = N3.frac (5727750271261689297918935986743287035279746001) (13700861375570482478918978159110457784941995926481) := rfl
  have hBridge3 : q11EdgeS002G002082F02LogY = N3.frac (-275103438499) (1923919817053) := rfl
  have hInt4 : (1923919817053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1923919817053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3701467462449248989604809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-275103438499 : Int) * (-275103438499 : Int) * (3701467462449248989604809 : Int) = (75681901873973075373001 : Int) * 1923919817053 * 1923919817053 := rfl
  have hBridge8 : (q11EdgeS002G002082F02LogY * q11EdgeS002G002082F02LogY) = N3.frac (75681901873973075373001) (3701467462449248989604809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082F02LogY ^ 2) = (q11EdgeS002G002082F02LogY * q11EdgeS002G002082F02LogY) := pow_two q11EdgeS002G002082F02LogY
  have hBridge10 : (q11EdgeS002G002082F02LogY ^ 2) = N3.frac (75681901873973075373001) (3701467462449248989604809) := hBridge9.trans hBridge8
  have hInt11 : (13700861375570482478918978159110457784941995926481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3701467462449248989604809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (50713292589201800713050291409829991043373354039851773617288691192008047129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5727750271261689297918935986743287035279746001 : Int) * (75681901873973075373001 : Int) * (50713292589201800713050291409829991043373354039851773617288691192008047129 : Int) = (433487033988249834080979723701727716693876091975133806159303613119001 : Int) * 13700861375570482478918978159110457784941995926481 * 3701467462449248989604809 := rfl
  have hBridge15 : (q11EdgeS002G002082F02LogP2 * (q11EdgeS002G002082F02LogY ^ 2)) = N3.frac (433487033988249834080979723701727716693876091975133806159303613119001) (50713292589201800713050291409829991043373354039851773617288691192008047129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (50713292589201800713050291409829991043373354039851773617288691192008047129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (50713292589201800713050291409829991043373354039851773617288691192008047129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (433487033988249834080979723701727716693876091975133806159303613119001 : Int) * 50713292589201800713050291409829991043373354039851773617288691192008047129 = (433487033988249834080979723701727716693876091975133806159303613119001 : Int) * 50713292589201800713050291409829991043373354039851773617288691192008047129 := rfl
  have hBridge19 : (q11EdgeS002G002082F02LogP2 * (q11EdgeS002G002082F02LogY ^ 2)) = q11EdgeS002G002082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082F02LogY ^ 2) 2 q11EdgeS002G002082F02LogP2 q11EdgeS002G002082F02LogP3 q11EdgeS002G002082F02LogP2_exact hBridge19
theorem q11EdgeS002G002082F02LogP4_exact : (q11EdgeS002G002082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G002082F02LogP4 := by
  have hBridge1 : q11EdgeS002G002082F02LogP4 = N3.frac (32807123169938355335214451956846335082070850991272833006524598565331938348351051895075492001) (187713602432599093346396009488003693208278642531719992852278200998696309678997592681714797557043361) := rfl
  have hBridge2 : q11EdgeS002G002082F02LogP3 = N3.frac (433487033988249834080979723701727716693876091975133806159303613119001) (50713292589201800713050291409829991043373354039851773617288691192008047129) := rfl
  have hBridge3 : q11EdgeS002G002082F02LogY = N3.frac (-275103438499) (1923919817053) := rfl
  have hInt4 : (1923919817053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1923919817053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3701467462449248989604809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-275103438499 : Int) * (-275103438499 : Int) * (3701467462449248989604809 : Int) = (75681901873973075373001 : Int) * 1923919817053 * 1923919817053 := rfl
  have hBridge8 : (q11EdgeS002G002082F02LogY * q11EdgeS002G002082F02LogY) = N3.frac (75681901873973075373001) (3701467462449248989604809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082F02LogY ^ 2) = (q11EdgeS002G002082F02LogY * q11EdgeS002G002082F02LogY) := pow_two q11EdgeS002G002082F02LogY
  have hBridge10 : (q11EdgeS002G002082F02LogY ^ 2) = N3.frac (75681901873973075373001) (3701467462449248989604809) := hBridge9.trans hBridge8
  have hInt11 : (50713292589201800713050291409829991043373354039851773617288691192008047129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3701467462449248989604809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (187713602432599093346396009488003693208278642531719992852278200998696309678997592681714797557043361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (433487033988249834080979723701727716693876091975133806159303613119001 : Int) * (75681901873973075373001 : Int) * (187713602432599093346396009488003693208278642531719992852278200998696309678997592681714797557043361 : Int) = (32807123169938355335214451956846335082070850991272833006524598565331938348351051895075492001 : Int) * 50713292589201800713050291409829991043373354039851773617288691192008047129 * 3701467462449248989604809 := rfl
  have hBridge15 : (q11EdgeS002G002082F02LogP3 * (q11EdgeS002G002082F02LogY ^ 2)) = N3.frac (32807123169938355335214451956846335082070850991272833006524598565331938348351051895075492001) (187713602432599093346396009488003693208278642531719992852278200998696309678997592681714797557043361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (187713602432599093346396009488003693208278642531719992852278200998696309678997592681714797557043361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (187713602432599093346396009488003693208278642531719992852278200998696309678997592681714797557043361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32807123169938355335214451956846335082070850991272833006524598565331938348351051895075492001 : Int) * 187713602432599093346396009488003693208278642531719992852278200998696309678997592681714797557043361 = (32807123169938355335214451956846335082070850991272833006524598565331938348351051895075492001 : Int) * 187713602432599093346396009488003693208278642531719992852278200998696309678997592681714797557043361 := rfl
  have hBridge19 : (q11EdgeS002G002082F02LogP3 * (q11EdgeS002G002082F02LogY ^ 2)) = q11EdgeS002G002082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082F02LogY ^ 2) 3 q11EdgeS002G002082F02LogP3 q11EdgeS002G002082F02LogP4 q11EdgeS002G002082F02LogP3_exact hBridge19
theorem q11EdgeS002G002082F02LogP5_exact : (q11EdgeS002G002082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G002082F02LogP5 := by
  have hBridge1 : q11EdgeS002G002082F02LogP5 = N3.frac (2482905476514623115554383689037507443449197588220741252246352539955750245768432166255134113242969710166926666865001) (694815791663399738340309483588331808850134275265206228710853738299510539998681887996837744927652116285696426754089867123049) := rfl
  have hBridge2 : q11EdgeS002G002082F02LogP4 = N3.frac (32807123169938355335214451956846335082070850991272833006524598565331938348351051895075492001) (187713602432599093346396009488003693208278642531719992852278200998696309678997592681714797557043361) := rfl
  have hBridge3 : q11EdgeS002G002082F02LogY = N3.frac (-275103438499) (1923919817053) := rfl
  have hInt4 : (1923919817053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1923919817053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3701467462449248989604809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-275103438499 : Int) * (-275103438499 : Int) * (3701467462449248989604809 : Int) = (75681901873973075373001 : Int) * 1923919817053 * 1923919817053 := rfl
  have hBridge8 : (q11EdgeS002G002082F02LogY * q11EdgeS002G002082F02LogY) = N3.frac (75681901873973075373001) (3701467462449248989604809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082F02LogY ^ 2) = (q11EdgeS002G002082F02LogY * q11EdgeS002G002082F02LogY) := pow_two q11EdgeS002G002082F02LogY
  have hBridge10 : (q11EdgeS002G002082F02LogY ^ 2) = N3.frac (75681901873973075373001) (3701467462449248989604809) := hBridge9.trans hBridge8
  have hInt11 : (187713602432599093346396009488003693208278642531719992852278200998696309678997592681714797557043361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3701467462449248989604809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (694815791663399738340309483588331808850134275265206228710853738299510539998681887996837744927652116285696426754089867123049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32807123169938355335214451956846335082070850991272833006524598565331938348351051895075492001 : Int) * (75681901873973075373001 : Int) * (694815791663399738340309483588331808850134275265206228710853738299510539998681887996837744927652116285696426754089867123049 : Int) = (2482905476514623115554383689037507443449197588220741252246352539955750245768432166255134113242969710166926666865001 : Int) * 187713602432599093346396009488003693208278642531719992852278200998696309678997592681714797557043361 * 3701467462449248989604809 := rfl
  have hBridge15 : (q11EdgeS002G002082F02LogP4 * (q11EdgeS002G002082F02LogY ^ 2)) = N3.frac (2482905476514623115554383689037507443449197588220741252246352539955750245768432166255134113242969710166926666865001) (694815791663399738340309483588331808850134275265206228710853738299510539998681887996837744927652116285696426754089867123049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (694815791663399738340309483588331808850134275265206228710853738299510539998681887996837744927652116285696426754089867123049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (694815791663399738340309483588331808850134275265206228710853738299510539998681887996837744927652116285696426754089867123049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2482905476514623115554383689037507443449197588220741252246352539955750245768432166255134113242969710166926666865001 : Int) * 694815791663399738340309483588331808850134275265206228710853738299510539998681887996837744927652116285696426754089867123049 = (2482905476514623115554383689037507443449197588220741252246352539955750245768432166255134113242969710166926666865001 : Int) * 694815791663399738340309483588331808850134275265206228710853738299510539998681887996837744927652116285696426754089867123049 := rfl
  have hBridge19 : (q11EdgeS002G002082F02LogP4 * (q11EdgeS002G002082F02LogY ^ 2)) = q11EdgeS002G002082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082F02LogY ^ 2) 4 q11EdgeS002G002082F02LogP4 q11EdgeS002G002082F02LogP5 q11EdgeS002G002082F02LogP4_exact hBridge19
theorem q11EdgeS002G002082F02LogP6_exact : (q11EdgeS002G002082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G002082F02LogP6 := by
  have hBridge1 : q11EdgeS002G002082F02LogP6 = N3.frac (187911008635930066853650098882327402784740111482524041972983641149049729189301302114013796392958984484539776576125593248380347515387238001) (2571838045237990280132217241404630899113410050007151724948937784570429403569478959205463841444413238590212650696937822258692618320526440292285142641) := rfl
  have hBridge2 : q11EdgeS002G002082F02LogP5 = N3.frac (2482905476514623115554383689037507443449197588220741252246352539955750245768432166255134113242969710166926666865001) (694815791663399738340309483588331808850134275265206228710853738299510539998681887996837744927652116285696426754089867123049) := rfl
  have hBridge3 : q11EdgeS002G002082F02LogY = N3.frac (-275103438499) (1923919817053) := rfl
  have hInt4 : (1923919817053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1923919817053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3701467462449248989604809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-275103438499 : Int) * (-275103438499 : Int) * (3701467462449248989604809 : Int) = (75681901873973075373001 : Int) * 1923919817053 * 1923919817053 := rfl
  have hBridge8 : (q11EdgeS002G002082F02LogY * q11EdgeS002G002082F02LogY) = N3.frac (75681901873973075373001) (3701467462449248989604809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082F02LogY ^ 2) = (q11EdgeS002G002082F02LogY * q11EdgeS002G002082F02LogY) := pow_two q11EdgeS002G002082F02LogY
  have hBridge10 : (q11EdgeS002G002082F02LogY ^ 2) = N3.frac (75681901873973075373001) (3701467462449248989604809) := hBridge9.trans hBridge8
  have hInt11 : (694815791663399738340309483588331808850134275265206228710853738299510539998681887996837744927652116285696426754089867123049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3701467462449248989604809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2571838045237990280132217241404630899113410050007151724948937784570429403569478959205463841444413238590212650696937822258692618320526440292285142641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2482905476514623115554383689037507443449197588220741252246352539955750245768432166255134113242969710166926666865001 : Int) * (75681901873973075373001 : Int) * (2571838045237990280132217241404630899113410050007151724948937784570429403569478959205463841444413238590212650696937822258692618320526440292285142641 : Int) = (187911008635930066853650098882327402784740111482524041972983641149049729189301302114013796392958984484539776576125593248380347515387238001 : Int) * 694815791663399738340309483588331808850134275265206228710853738299510539998681887996837744927652116285696426754089867123049 * 3701467462449248989604809 := rfl
  have hBridge15 : (q11EdgeS002G002082F02LogP5 * (q11EdgeS002G002082F02LogY ^ 2)) = N3.frac (187911008635930066853650098882327402784740111482524041972983641149049729189301302114013796392958984484539776576125593248380347515387238001) (2571838045237990280132217241404630899113410050007151724948937784570429403569478959205463841444413238590212650696937822258692618320526440292285142641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2571838045237990280132217241404630899113410050007151724948937784570429403569478959205463841444413238590212650696937822258692618320526440292285142641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2571838045237990280132217241404630899113410050007151724948937784570429403569478959205463841444413238590212650696937822258692618320526440292285142641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (187911008635930066853650098882327402784740111482524041972983641149049729189301302114013796392958984484539776576125593248380347515387238001 : Int) * 2571838045237990280132217241404630899113410050007151724948937784570429403569478959205463841444413238590212650696937822258692618320526440292285142641 = (187911008635930066853650098882327402784740111482524041972983641149049729189301302114013796392958984484539776576125593248380347515387238001 : Int) * 2571838045237990280132217241404630899113410050007151724948937784570429403569478959205463841444413238590212650696937822258692618320526440292285142641 := rfl
  have hBridge19 : (q11EdgeS002G002082F02LogP5 * (q11EdgeS002G002082F02LogY ^ 2)) = q11EdgeS002G002082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082F02LogY ^ 2) 5 q11EdgeS002G002082F02LogP5 q11EdgeS002G002082F02LogP6 q11EdgeS002G002082F02LogP5_exact hBridge19
def q11EdgeS002G002082F02LogPositive : QI := ⟨((3494006390275 : Rat) / 1099511627776), ((873501597581 : Rat) / 274877906944)⟩
theorem q11EdgeS002G002082F02LogPositive_exact : logPos q11EdgeS002G002082F02LogArgument q11EdgeS002G002082F02LogK = q11EdgeS002G002082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G002082F02LogArgument q11EdgeS002G002082F02LogK q11EdgeS002G002082F02LogDown q11EdgeS002G002082F02LogUp q11EdgeS002G002082F02LogY q11EdgeS002G002082F02LogH0 q11EdgeS002G002082F02LogP6 q11EdgeS002G002082F02LogPositive
    q11EdgeS002G002082F02LogDown_exact q11EdgeS002G002082F02LogUp_exact q11EdgeS002G002082F02LogY_exact q11EdgeS002G002082F02LogH0_exact q11EdgeS002G002082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082F02LogDown = N3.frac (824408189277) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G002082F02LogUp = N3.frac (412204094639) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G002082F02LogY = N3.frac (-275103438499) (1923919817053) := rfl
  have hBridge7 : q11EdgeS002G002082F02LogH0 = N3.frac (2424149536784339993327868681632856818090806864515396116906045268009484209156922575895834840369064851389942943868156584594504012) (2407536718113680093349172360633569717665715263793939582483108203207804021095432741909042786174314582929938118702921389581364785) := rfl
  have hBridge8 : q11EdgeS002G002082F02LogP6 = N3.frac (187911008635930066853650098882327402784740111482524041972983641149049729189301302114013796392958984484539776576125593248380347515387238001) (2571838045237990280132217241404630899113410050007151724948937784570429403569478959205463841444413238590212650696937822258692618320526440292285142641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (824408189277 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 824408189276 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G002082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1923919817053 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1923919817052 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-275103438499 : Int) * 1 < (0 : Int) * 1923919817053 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 275103438498 rfl
  have hBridge16 : q11EdgeS002G002082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G002082F02LogY) = N3.frac (275103438499) (1923919817053) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-275103438499) (1923919817053))
  have hInt18 : (1923919817053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2407536718113680093349172360633569717665715263793939582483108203207804021095432741909042786174314582929938118702921389581364785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4631907602261651436452907650119101590381743772528825876221036737778361860007802713467511763142836710158236542051535517500019877415256678605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-275103438499 : Int) * (2424149536784339993327868681632856818090806864515396116906045268009484209156922575895834840369064851389942943868156584594504012 : Int) * (4631907602261651436452907650119101590381743772528825876221036737778361860007802713467511763142836710158236542051535517500019877415256678605 : Int) = (-666891873005130015580779392200332836553317116849498301085885638549157111282513102498064459837732514806495743325552424134496025318650757988 : Int) * 1923919817053 * 2407536718113680093349172360633569717665715263793939582483108203207804021095432741909042786174314582929938118702921389581364785 := rfl
  have hBridge22 : (q11EdgeS002G002082F02LogY * q11EdgeS002G002082F02LogH0) = N3.frac (-666891873005130015580779392200332836553317116849498301085885638549157111282513102498064459837732514806495743325552424134496025318650757988) (4631907602261651436452907650119101590381743772528825876221036737778361860007802713467511763142836710158236542051535517500019877415256678605) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4631907602261651436452907650119101590381743772528825876221036737778361860007802713467511763142836710158236542051535517500019877415256678605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4631907602261651436452907650119101590381743772528825876221036737778361860007802713467511763142836710158236542051535517500019877415256678605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-666891873005130015580779392200332836553317116849498301085885638549157111282513102498064459837732514806495743325552424134496025318650757988 : Int) * (4631907602261651436452907650119101590381743772528825876221036737778361860007802713467511763142836710158236542051535517500019877415256678605 : Int) = (-1333783746010260031161558784400665673106634233698996602171771277098314222565026204996128919675465029612991486651104848268992050637301515976 : Int) * 1 * 4631907602261651436452907650119101590381743772528825876221036737778361860007802713467511763142836710158236542051535517500019877415256678605 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G002082F02LogY * q11EdgeS002G002082F02LogH0)) = N3.frac (-1333783746010260031161558784400665673106634233698996602171771277098314222565026204996128919675465029612991486651104848268992050637301515976) (4631907602261651436452907650119101590381743772528825876221036737778361860007802713467511763142836710158236542051535517500019877415256678605) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1923919817053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2571838045237990280132217241404630899113410050007151724948937784570429403569478959205463841444413238590212650696937822258692618320526440292285142641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4948010181484219397597367615734449816169262763308730928005373758257419664309043864369108844069742117257413162565218807947260133478188785121782559477182729256973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (275103438499 : Int) * (187911008635930066853650098882327402784740111482524041972983641149049729189301302114013796392958984484539776576125593248380347515387238001 : Int) * (4948010181484219397597367615734449816169262763308730928005373758257419664309043864369108844069742117257413162565218807947260133478188785121782559477182729256973 : Int) = (51694964607559645028338088411539625289974152594930956494203599742380687866321555894903213122027900024772083641629367933905692564059580485577579200499 : Int) * 1923919817053 * 2571838045237990280132217241404630899113410050007151724948937784570429403569478959205463841444413238590212650696937822258692618320526440292285142641 := rfl
  have hBridge32 : ((-q11EdgeS002G002082F02LogY) * q11EdgeS002G002082F02LogP6) = N3.frac (51694964607559645028338088411539625289974152594930956494203599742380687866321555894903213122027900024772083641629367933905692564059580485577579200499) (4948010181484219397597367615734449816169262763308730928005373758257419664309043864369108844069742117257413162565218807947260133478188785121782559477182729256973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1923919817053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1923919817053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3701467462449248989604809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-275103438499 : Int) * (-275103438499 : Int) * (3701467462449248989604809 : Int) = (75681901873973075373001 : Int) * 1923919817053 * 1923919817053 := rfl
  have hBridge37 : (q11EdgeS002G002082F02LogY * q11EdgeS002G002082F02LogY) = N3.frac (75681901873973075373001) (3701467462449248989604809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G002082F02LogY ^ 2) = (q11EdgeS002G002082F02LogY * q11EdgeS002G002082F02LogY) := pow_two q11EdgeS002G002082F02LogY
  have hBridge39 : (q11EdgeS002G002082F02LogY ^ 2) = N3.frac (75681901873973075373001) (3701467462449248989604809) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3701467462449248989604809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3701467462449248989604809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3701467462449248989604809 - (75681901873973075373001 : Int) * 1) * (3701467462449248989604809 : Int) = (3625785560575275914231808 : Int) * 1 * 3701467462449248989604809 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G002082F02LogY ^ 2)) = N3.frac (3625785560575275914231808) (3701467462449248989604809) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4948010181484219397597367615734449816169262763308730928005373758257419664309043864369108844069742117257413162565218807947260133478188785121782559477182729256973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3701467462449248989604809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4846840895295568254133490162347849664975554242678055268362228580022672657009842452631739376363587079763596893799260478685124501448305069038512062012401570021376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3625785560575275914231808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (51694964607559645028338088411539625289974152594930956494203599742380687866321555894903213122027900024772083641629367933905692564059580485577579200499 : Int) * 3701467462449248989604809 * (4846840895295568254133490162347849664975554242678055268362228580022672657009842452631739376363587079763596893799260478685124501448305069038512062012401570021376 : Int) = (51694964607559645028338088411539625289974152594930956494203599742380687866321555894903213122027900024772083641629367933905692564059580485577579200499 : Int) * 4948010181484219397597367615734449816169262763308730928005373758257419664309043864369108844069742117257413162565218807947260133478188785121782559477182729256973 * (3625785560575275914231808 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G002082F02LogY) * q11EdgeS002G002082F02LogP6) / ((1 : Rat) - (q11EdgeS002G002082F02LogY ^ 2))) = N3.frac (51694964607559645028338088411539625289974152594930956494203599742380687866321555894903213122027900024772083641629367933905692564059580485577579200499) (4846840895295568254133490162347849664975554242678055268362228580022672657009842452631739376363587079763596893799260478685124501448305069038512062012401570021376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4846840895295568254133490162347849664975554242678055268362228580022672657009842452631739376363587079763596893799260478685124501448305069038512062012401570021376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2423420447647784127066745081173924832487777121339027634181114290011336328504921226315869688181793539881798446899630239342562250724152534519256031006200785010688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (51694964607559645028338088411539625289974152594930956494203599742380687866321555894903213122027900024772083641629367933905692564059580485577579200499 : Int) * (2423420447647784127066745081173924832487777121339027634181114290011336328504921226315869688181793539881798446899630239342562250724152534519256031006200785010688 : Int) = (51694964607559645028338088411539625289974152594930956494203599742380687866321555894903213122027900024772083641629367933905692564059580485577579200499 : Int) * 1 * 4846840895295568254133490162347849664975554242678055268362228580022672657009842452631739376363587079763596893799260478685124501448305069038512062012401570021376 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G002082F02LogY) * q11EdgeS002G002082F02LogP6) / ((1 : Rat) - (q11EdgeS002G002082F02LogY ^ 2)))) = N3.frac (51694964607559645028338088411539625289974152594930956494203599742380687866321555894903213122027900024772083641629367933905692564059580485577579200499) (2423420447647784127066745081173924832487777121339027634181114290011336328504921226315869688181793539881798446899630239342562250724152534519256031006200785010688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS002G002082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G002082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G002082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G002082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((412204094639 : Int) * 1099511627776 - (824408189277 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G002082F02LogUp - q11EdgeS002G002082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (824408189277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (824408189277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (824408189277 : Int) = (1 : Int) * 1099511627776 * (824408189277 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G002082F02LogUp - q11EdgeS002G002082F02LogDown) / q11EdgeS002G002082F02LogDown) = N3.frac (1) (824408189277) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (4631907602261651436452907650119101590381743772528825876221036737778361860007802713467511763142836710158236542051535517500019877415256678605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2423420447647784127066745081173924832487777121339027634181114290011336328504921226315869688181793539881798446899630239342562250724152534519256031006200785010688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2799050617033190666762090568755883181523382575146576917479187004963093459423184016394829489849971538563477206169072926440659399586396177369740715812161906687344640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1333783746010260031161558784400665673106634233698996602171771277098314222565026204996128919675465029612991486651104848268992050637301515976 : Int) * 2423420447647784127066745081173924832487777121339027634181114290011336328504921226315869688181793539881798446899630239342562250724152534519256031006200785010688 - (51694964607559645028338088411539625289974152594930956494203599742380687866321555894903213122027900024772083641629367933905692564059580485577579200499 : Int) * 4631907602261651436452907650119101590381743772528825876221036737778361860007802713467511763142836710158236542051535517500019877415256678605) * (2799050617033190666762090568755883181523382575146576917479187004963093459423184016394829489849971538563477206169072926440659399586396177369740715812161906687344640 : Int) = (-806002307928708033572449357169458395549000809001033646788787834045535744253585046742845562171138880474548108128660032979692560662146352652911570115977202623137113 : Int) * 4631907602261651436452907650119101590381743772528825876221036737778361860007802713467511763142836710158236542051535517500019877415256678605 * 2423420447647784127066745081173924832487777121339027634181114290011336328504921226315869688181793539881798446899630239342562250724152534519256031006200785010688 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G002082F02LogY * q11EdgeS002G002082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G002082F02LogY) * q11EdgeS002G002082F02LogP6) / ((1 : Rat) - (q11EdgeS002G002082F02LogY ^ 2))))) = N3.frac (-806002307928708033572449357169458395549000809001033646788787834045535744253585046742845562171138880474548108128660032979692560662146352652911570115977202623137113) (2799050617033190666762090568755883181523382575146576917479187004963093459423184016394829489849971538563477206169072926440659399586396177369740715812161906687344640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G002082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2799050617033190666762090568755883181523382575146576917479187004963093459423184016394829489849971538563477206169072926440659399586396177369740715812161906687344640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (53387653675712407431833087325208343153445865157062090253432979678403729618514709785362806126594000598210853694325884369672000877120898768801512066119421132800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-806002307928708033572449357169458395549000809001033646788787834045535744253585046742845562171138880474548108128660032979692560662146352652911570115977202623137113 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 2799050617033190666762090568755883181523382575146576917479187004963093459423184016394829489849971538563477206169072926440659399586396177369740715812161906687344640) * (53387653675712407431833087325208343153445865157062090253432979678403729618514709785362806126594000598210853694325884369672000877120898768801512066119421132800000000000000000000 : Int) = (169654234109438870828863874021787662279162511352634237394995678001401951768548231128576700538601896140444224252148560284091971306154929558462841971820018112910530051790340034763 : Int) * 2799050617033190666762090568755883181523382575146576917479187004963093459423184016394829489849971538563477206169072926440659399586396177369740715812161906687344640 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G002082F02LogY * q11EdgeS002G002082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G002082F02LogY) * q11EdgeS002G002082F02LogP6) / ((1 : Rat) - (q11EdgeS002G002082F02LogY ^ 2))))) + ((q11EdgeS002G002082F02LogK : Rat) * L2.lo)) = N3.frac (169654234109438870828863874021787662279162511352634237394995678001401951768548231128576700538601896140444224252148560284091971306154929558462841971820018112910530051790340034763) (53387653675712407431833087325208343153445865157062090253432979678403729618514709785362806126594000598210853694325884369672000877120898768801512066119421132800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (4631907602261651436452907650119101590381743772528825876221036737778361860007802713467511763142836710158236542051535517500019877415256678605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2423420447647784127066745081173924832487777121339027634181114290011336328504921226315869688181793539881798446899630239342562250724152534519256031006200785010688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2799050617033190666762090568755883181523382575146576917479187004963093459423184016394829489849971538563477206169072926440659399586396177369740715812161906687344640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1333783746010260031161558784400665673106634233698996602171771277098314222565026204996128919675465029612991486651104848268992050637301515976 : Int) * 2423420447647784127066745081173924832487777121339027634181114290011336328504921226315869688181793539881798446899630239342562250724152534519256031006200785010688 + (51694964607559645028338088411539625289974152594930956494203599742380687866321555894903213122027900024772083641629367933905692564059580485577579200499 : Int) * 4631907602261651436452907650119101590381743772528825876221036737778361860007802713467511763142836710158236542051535517500019877415256678605) * (2799050617033190666762090568755883181523382575146576917479187004963093459423184016394829489849971538563477206169072926440659399586396177369740715812161906687344640 : Int) = (-806002307809292665328986577153997411318344274581193354294497324543925428848685657771642768053912458162663659071436519767528720734824202829933939194292994669984423 : Int) * 4631907602261651436452907650119101590381743772528825876221036737778361860007802713467511763142836710158236542051535517500019877415256678605 * 2423420447647784127066745081173924832487777121339027634181114290011336328504921226315869688181793539881798446899630239342562250724152534519256031006200785010688 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G002082F02LogY * q11EdgeS002G002082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G002082F02LogY) * q11EdgeS002G002082F02LogP6) / ((1 : Rat) - (q11EdgeS002G002082F02LogY ^ 2))))) = N3.frac (-806002307809292665328986577153997411318344274581193354294497324543925428848685657771642768053912458162663659071436519767528720734824202829933939194292994669984423) (2799050617033190666762090568755883181523382575146576917479187004963093459423184016394829489849971538563477206169072926440659399586396177369740715812161906687344640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2799050617033190666762090568755883181523382575146576917479187004963093459423184016394829489849971538563477206169072926440659399586396177369740715812161906687344640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (824408189277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2799050617033190666762090568755883181523382575146576917479187004963093459423184016394829489849971538563477206169072926440659399586396177369740715812161906687344640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-806002307809292665328986577153997411318344274581193354294497324543925428848685657771642768053912458162663659071436519767528720734824202829933939194292994669984423 : Int) * 824408189277 + (1 : Int) * 2799050617033190666762090568755883181523382575146576917479187004963093459423184016394829489849971538563477206169072926440659399586396177369740715812161906687344640) * (2799050617033190666762090568755883181523382575146576917479187004963093459423184016394829489849971538563477206169072926440659399586396177369740715812161906687344640 : Int) = (-806002307805897441150672752120693234575710503601252459974119644269894854451933002089904145255548635778673253636249685517605567873939719236914469294166435454696103 : Int) * 2799050617033190666762090568755883181523382575146576917479187004963093459423184016394829489849971538563477206169072926440659399586396177369740715812161906687344640 * 824408189277 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G002082F02LogY * q11EdgeS002G002082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G002082F02LogY) * q11EdgeS002G002082F02LogP6) / ((1 : Rat) - (q11EdgeS002G002082F02LogY ^ 2))))) + ((q11EdgeS002G002082F02LogUp - q11EdgeS002G002082F02LogDown) / q11EdgeS002G002082F02LogDown)) = N3.frac (-806002307805897441150672752120693234575710503601252459974119644269894854451933002089904145255548635778673253636249685517605567873939719236914469294166435454696103) (2799050617033190666762090568755883181523382575146576917479187004963093459423184016394829489849971538563477206169072926440659399586396177369740715812161906687344640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G002082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2799050617033190666762090568755883181523382575146576917479187004963093459423184016394829489849971538563477206169072926440659399586396177369740715812161906687344640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (53387653675712407431833087325208343153445865157062090253432979678403729618514709785362806126594000598210853694325884369672000877120898768801512066119421132800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-806002307805897441150672752120693234575710503601252459974119644269894854451933002089904145255548635778673253636249685517605567873939719236914469294166435454696103 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 2799050617033190666762090568755883181523382575146576917479187004963093459423184016394829489849971538563477206169072926440659399586396177369740715812161906687344640) * (53387653675712407431833087325208343153445865157062090253432979678403729618514709785362806126594000598210853694325884369672000877120898768801512066119421132800000000000000000000 : Int) = (169654234111781296984636500100086824463059544247599611439839067563081291642606916043695049312800545828742430618528492785978422623351813676508656444395067476147714835326503546677 : Int) * 2799050617033190666762090568755883181523382575146576917479187004963093459423184016394829489849971538563477206169072926440659399586396177369740715812161906687344640 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G002082F02LogY * q11EdgeS002G002082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G002082F02LogY) * q11EdgeS002G002082F02LogP6) / ((1 : Rat) - (q11EdgeS002G002082F02LogY ^ 2))))) + ((q11EdgeS002G002082F02LogUp - q11EdgeS002G002082F02LogDown) / q11EdgeS002G002082F02LogDown)) + ((q11EdgeS002G002082F02LogK : Rat) * L2.hi)) = N3.frac (169654234111781296984636500100086824463059544247599611439839067563081291642606916043695049312800545828742430618528492785978422623351813676508656444395067476147714835326503546677) (53387653675712407431833087325208343153445865157062090253432979678403729618514709785362806126594000598210853694325884369672000877120898768801512066119421132800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (53387653675712407431833087325208343153445865157062090253432979678403729618514709785362806126594000598210853694325884369672000877120898768801512066119421132800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3494006390275 : Int) * 53387653675712407431833087325208343153445865157062090253432979678403729618514709785362806126594000598210853694325884369672000877120898768801512066119421132800000000000000000000 ≤ (169654234109438870828863874021787662279162511352634237394995678001401951768548231128576700538601896140444224252148560284091971306154929558462841971820018112910530051790340034763 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31970461082311878957094168110829238320040013276482543029368700616223664402123293640108037994025375379708287362116898517266104528233370743105877340981254774962354694806556377088 rfl
  have hInt115 : (169654234109438870828863874021787662279162511352634237394995678001401951768548231128576700538601896140444224252148560284091971306154929558462841971820018112910530051790340034763 : Int) * 1099511627776 < ((3494006390275 : Int)+1) * 53387653675712407431833087325208343153445865157062090253432979678403729618514709785362806126594000598210853694325884369672000877120898768801512066119421132800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21417192593400528474738919214379104833405851880579547224064279062180065216391416145254768132568625218502566332208985852405896348887528025695634725138166357837645305193443622911 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G002082F02LogY * q11EdgeS002G002082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G002082F02LogY) * q11EdgeS002G002082F02LogP6) / ((1 : Rat) - (q11EdgeS002G002082F02LogY ^ 2))))) + ((q11EdgeS002G002082F02LogK : Rat) * L2.lo))) = N3.frac (3494006390275) 1099511627776 := root129_rdn_cert (3494006390275 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (53387653675712407431833087325208343153445865157062090253432979678403729618514709785362806126594000598210853694325884369672000877120898768801512066119421132800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3494006390324 : Int)-1) * 53387653675712407431833087325208343153445865157062090253432979678403729618514709785362806126594000598210853694325884369672000877120898768801512066119421132800000000000000000000 < (169654234111781296984636500100086824463059544247599611439839067563081291642606916043695049312800545828742430618528492785978422623351813676508656444395067476147714835326503546677 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44887880126754560522005018814478460474634536939958686819923813128252129485089276347144932679469247865153135644654727264335420534225836725324733863718374518107703041465465700351 rfl
  have hInt119 : (169654234111781296984636500100086824463059544247599611439839067563081291642606916043695049312800545828742430618528492785978422623351813676508656444395067476147714835326503546677 : Int) * 1099511627776 ≤ (3494006390324 : Int) * 53387653675712407431833087325208343153445865157062090253432979678403729618514709785362806126594000598210853694325884369672000877120898768801512066119421132800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8499773548957846909828068510729882678811328217103403433509166550151600133425433438217873447124752733057718049671157105336580342895062043476778202401046614692296958534534299648 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G002082F02LogY * q11EdgeS002G002082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G002082F02LogY) * q11EdgeS002G002082F02LogP6) / ((1 : Rat) - (q11EdgeS002G002082F02LogY ^ 2))))) + ((q11EdgeS002G002082F02LogUp - q11EdgeS002G002082F02LogDown) / q11EdgeS002G002082F02LogDown)) + ((q11EdgeS002G002082F02LogK : Rat) * L2.hi))) = N3.frac (3494006390324) 1099511627776 := root129_rup_cert (3494006390324 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G002082F02LogPositive.lo = N3.frac (3494006390275) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G002082F02LogPositive.hi = N3.frac (873501597581) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3494006390275 : Int) * 1099511627776 = (3494006390275 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G002082F02LogY * q11EdgeS002G002082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G002082F02LogY) * q11EdgeS002G002082F02LogP6) / ((1 : Rat) - (q11EdgeS002G002082F02LogY ^ 2))))) + ((q11EdgeS002G002082F02LogK : Rat) * L2.lo))) = q11EdgeS002G002082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3494006390324 : Int) * 274877906944 = (873501597581 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G002082F02LogY * q11EdgeS002G002082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G002082F02LogY) * q11EdgeS002G002082F02LogP6) / ((1 : Rat) - (q11EdgeS002G002082F02LogY ^ 2))))) + ((q11EdgeS002G002082F02LogUp - q11EdgeS002G002082F02LogDown) / q11EdgeS002G002082F02LogDown)) + ((q11EdgeS002G002082F02LogK : Rat) * L2.hi))) = q11EdgeS002G002082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G002082F02LogValue : QI := ⟨((3494006390275 : Rat) / 1099511627776), ((873501597581 : Rat) / 274877906944)⟩
theorem q11EdgeS002G002082F02LogValue_exact : logI q11EdgeS002G002082F02LogArgument = q11EdgeS002G002082F02LogValue := by
  refine q11LogI082_exact q11EdgeS002G002082F02LogArgument q11EdgeS002G002082F02LogK q11EdgeS002G002082F02LogPositive q11EdgeS002G002082F02LogValue q11EdgeS002G002082F02LogK_exact q11EdgeS002G002082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082F02LogArgument = N3.frac (967458942220633387236105439850449079291561) (40321816994100708375080764285314025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40321816994100708375080764285314025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40321816994100708375080764285314024999999 rfl
  have hInt7 : (0 : Int) * 40321816994100708375080764285314025000000 < (967458942220633387236105439850449079291561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 967458942220633387236105439850449079291560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G002082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G002082F02LogPositive.lo = N3.frac (3494006390275) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G002082F02LogPositive.hi = N3.frac (873501597581) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G002082F02LogValue.lo = N3.frac (3494006390275) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G002082F02LogValue.hi = N3.frac (873501597581) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3494006390275 : Int) * 1099511627776 = (3494006390275 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G002082F02LogPositive.lo = q11EdgeS002G002082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (873501597581 : Int) * 274877906944 = (873501597581 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G002082F02LogPositive.hi = q11EdgeS002G002082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G002082F02AtanMagnitude : Rat := ((983166726654768038669 : Rat) / 29019473110000000000)
def q11EdgeS002G002082F02AtanReduced : Rat := ((29019473110000000000 : Rat) / 983166726654768038669)
def q11EdgeS002G002082F02AtanRatio : Rat := ((29019473110000000000 : Rat) / 983166726654768038669)
def q11EdgeS002G002082F02AtanDown : Rat := ((32453547553 : Rat) / 1099511627776)
def q11EdgeS002G002082F02AtanUp : Rat := ((16226773777 : Rat) / 549755813888)
def q11EdgeS002G002082F02AtanIndex : Nat := 0
theorem q11EdgeS002G002082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G002082F02AtanArgument = q11EdgeS002G002082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G002082F02AtanArgument = N3.frac (983166726654768038669) (29019473110000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (29019473110000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29019473109999999999 rfl
  have hInt5 : (0 : Int) * 29019473110000000000 ≤ (983166726654768038669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 983166726654768038669 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G002082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G002082F02AtanMagnitude = N3.frac (983166726654768038669) (29019473110000000000) := rfl
  have hInt8 : (29019473110000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29019473110000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (983166726654768038669 : Int) * 29019473110000000000 = (983166726654768038669 : Int) * 29019473110000000000 := rfl
  have hBridge11 : q11EdgeS002G002082F02AtanArgument = q11EdgeS002G002082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G002082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G002082F02AtanMagnitude = q11EdgeS002G002082F02AtanReduced := by
  have hBridge1 : q11EdgeS002G002082F02AtanMagnitude = N3.frac (983166726654768038669) (29019473110000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (29019473110000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29019473109999999999 rfl
  have hInt5 : (1 : Int) * 29019473110000000000 < (983166726654768038669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 954147253544768038668 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G002082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (29019473110000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (983166726654768038669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (983166726654768038669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 29019473110000000000 * (983166726654768038669 : Int) = (29019473110000000000 : Int) * 1 * (983166726654768038669 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G002082F02AtanMagnitude) = N3.frac (29019473110000000000) (983166726654768038669) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G002082F02AtanReduced = N3.frac (29019473110000000000) (983166726654768038669) := rfl
  have hInt14 : (983166726654768038669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (983166726654768038669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (29019473110000000000 : Int) * 983166726654768038669 = (29019473110000000000 : Int) * 983166726654768038669 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G002082F02AtanMagnitude) = q11EdgeS002G002082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G002082F02AtanIndex_exact : atIdx q11EdgeS002G002082F02AtanReduced = q11EdgeS002G002082F02AtanIndex := by
  have hBridge1 : q11EdgeS002G002082F02AtanReduced = N3.frac (29019473110000000000) (983166726654768038669) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (983166726654768038669 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 983166726654768038668 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (29019473110000000000 : Int) * 8 < (1 : Int) * 983166726654768038669 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 751010941774768038668 rfl
  have hBridge13 : q11EdgeS002G002082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G002082F02AtanIndex]
theorem q11EdgeS002G002082F02AtanRatio_exact : (q11EdgeS002G002082F02AtanReduced - (q11EdgeS002G002082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G002082F02AtanReduced * ((q11EdgeS002G002082F02AtanIndex : Rat) / 4)) = q11EdgeS002G002082F02AtanRatio := by
  have hBridge1 : q11EdgeS002G002082F02AtanReduced = N3.frac (29019473110000000000) (983166726654768038669) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G002082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G002082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G002082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G002082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (983166726654768038669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (983166726654768038669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((29019473110000000000 : Int) * 1 - (0 : Int) * 983166726654768038669) * (983166726654768038669 : Int) = (29019473110000000000 : Int) * 983166726654768038669 * 1 := rfl
  have hBridge16 : (q11EdgeS002G002082F02AtanReduced - ((q11EdgeS002G002082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (29019473110000000000) (983166726654768038669) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (983166726654768038669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29019473110000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 983166726654768038669 * 1 := rfl
  have hBridge22 : (q11EdgeS002G002082F02AtanReduced * ((q11EdgeS002G002082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G002082F02AtanReduced * ((q11EdgeS002G002082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (983166726654768038669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (983166726654768038669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (29019473110000000000 : Int) * 1 * (983166726654768038669 : Int) = (29019473110000000000 : Int) * 983166726654768038669 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G002082F02AtanReduced - ((q11EdgeS002G002082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G002082F02AtanReduced * ((q11EdgeS002G002082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (29019473110000000000) (983166726654768038669) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G002082F02AtanRatio = N3.frac (29019473110000000000) (983166726654768038669) := rfl
  have hInt35 : (983166726654768038669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (983166726654768038669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (29019473110000000000 : Int) * 983166726654768038669 = (29019473110000000000 : Int) * 983166726654768038669 := rfl
  have hBridge38 : ((q11EdgeS002G002082F02AtanReduced - ((q11EdgeS002G002082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G002082F02AtanReduced * ((q11EdgeS002G002082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G002082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G002082F02AtanDown_exact : rdn q11EdgeS002G002082F02AtanRatio = q11EdgeS002G002082F02AtanDown := by
  have hBridge1 : q11EdgeS002G002082F02AtanRatio = N3.frac (29019473110000000000) (983166726654768038669) := rfl
  have hInt2 : 0 < (983166726654768038669 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (32453547553 : Int) * 983166726654768038669 ≤ (29019473110000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 360093946231065673043 rfl
  have hInt4 : (29019473110000000000 : Int) * 1099511627776 < ((32453547553 : Int)+1) * 983166726654768038669 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 623072780423702365625 rfl
  have hBridge5 : (rdn q11EdgeS002G002082F02AtanRatio) = N3.frac (32453547553) 1099511627776 := root129_rdn_cert (32453547553 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G002082F02AtanDown = N3.frac (32453547553) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32453547553 : Int) * 1099511627776 = (32453547553 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G002082F02AtanRatio) = q11EdgeS002G002082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G002082F02AtanUp_exact : rup q11EdgeS002G002082F02AtanRatio = q11EdgeS002G002082F02AtanUp := by
  have hBridge1 : q11EdgeS002G002082F02AtanRatio = N3.frac (29019473110000000000) (983166726654768038669) := rfl
  have hInt2 : 0 < (983166726654768038669 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((32453547554 : Int)-1) * 983166726654768038669 < (29019473110000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 360093946231065673042 rfl
  have hInt4 : (29019473110000000000 : Int) * 1099511627776 ≤ (32453547554 : Int) * 983166726654768038669 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 623072780423702365626 rfl
  have hBridge5 : (rup q11EdgeS002G002082F02AtanRatio) = N3.frac (32453547554) 1099511627776 := root129_rup_cert (32453547554 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G002082F02AtanUp = N3.frac (16226773777) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32453547554 : Int) * 549755813888 = (16226773777 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G002082F02AtanRatio) = q11EdgeS002G002082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G002082F02AtanH0 : Rat := ((1277842684471562767744985422077975028290173960272031232060455329851935312818862553049603611596079193475925135492759352014739 : Rat) / (495 * 2 ^ 400))
def q11EdgeS002G002082F02AtanH1 : Rat := ((352253746276456036076358896210656848718621452829268579032753439145051349919158891945308736395332909 : Rat) / (495 * 2 ^ 320))
def q11EdgeS002G002082F02AtanH2 : Rat := ((174809082520741937166149109758513082200683737744466858836998034504006704659 : Rat) / (495 * 2 ^ 240))
def q11EdgeS002G002082F02AtanH3 : Rat := ((144590689401278009798084223896444297974945933799359 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G002082F02AtanH4 : Rat := ((13288704921021947431177655 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G002082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G002082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G002082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G002082F02AtanP1 : Rat := ((1053232748774832287809 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G002082F02AtanP2 : Rat := ((1109299223091788984056765012495329010020481 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G002082F02AtanP3 : Rat := ((1168350269950750822807191943020076770943252988672124379176616129 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G002082F02AtanP4 : Rat := ((1230544766352046626396682850103480585540766950567132399003480276589413766908039471361 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G002082F02AtanP5 : Rat := ((1296050046755449820307855266939343004188025515861768396826695600036541583892569448477490209737518564938049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G002082F02AtanP6 : Rat := ((1365042353293992321061435210592831226792191163931594795586976511695718320281390996448435519184174127900038557082211039022944641 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G002082F02AtanH6_exact : hsum (-q11EdgeS002G002082F02AtanDown ^ 2) 6 0 = q11EdgeS002G002082F02AtanH6 := by
  have hBridge1 : q11EdgeS002G002082F02AtanDown = N3.frac (32453547553) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32453547553 : Int) * (32453547553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1053232748774832287809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G002082F02AtanDown * q11EdgeS002G002082F02AtanDown) = N3.frac (1053232748774832287809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082F02AtanDown ^ 2) = (q11EdgeS002G002082F02AtanDown * q11EdgeS002G002082F02AtanDown) := pow_two q11EdgeS002G002082F02AtanDown
  have hBridge8 : (q11EdgeS002G002082F02AtanDown ^ 2) = N3.frac (1053232748774832287809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082F02AtanDown ^ 2)) = N3.frac (-1053232748774832287809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1053232748774832287809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G002082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G002082F02AtanH5_exact : hsum (-q11EdgeS002G002082F02AtanDown ^ 2) 5 1 = q11EdgeS002G002082F02AtanH5 := by
  have hBridge1 : q11EdgeS002G002082F02AtanDown = N3.frac (32453547553) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32453547553 : Int) * (32453547553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1053232748774832287809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G002082F02AtanDown * q11EdgeS002G002082F02AtanDown) = N3.frac (1053232748774832287809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082F02AtanDown ^ 2) = (q11EdgeS002G002082F02AtanDown * q11EdgeS002G002082F02AtanDown) := pow_two q11EdgeS002G002082F02AtanDown
  have hBridge8 : (q11EdgeS002G002082F02AtanDown ^ 2) = N3.frac (1053232748774832287809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082F02AtanDown ^ 2)) = N3.frac (-1053232748774832287809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1053232748774832287809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1053232748774832287809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G002082F02AtanDown ^ 2)) * q11EdgeS002G002082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G002082F02AtanDown ^ 2)) * q11EdgeS002G002082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G002082F02AtanDown ^ 2)) * q11EdgeS002G002082F02AtanH6)) = q11EdgeS002G002082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082F02AtanDown ^ 2) 5 0 q11EdgeS002G002082F02AtanH6 q11EdgeS002G002082F02AtanH5 q11EdgeS002G002082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_eb37f68b822898e7 : q11EdgeS002G002082F02AtanH4 = N3.frac (13288704921021947431177655) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G002082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082F02AtanH4_exact : hsum (-q11EdgeS002G002082F02AtanDown ^ 2) 4 2 = q11EdgeS002G002082F02AtanH4 := by
  have hBridge1 : q11EdgeS002G002082F02AtanDown = N3.frac (32453547553) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32453547553 : Int) * (32453547553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1053232748774832287809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G002082F02AtanDown * q11EdgeS002G002082F02AtanDown) = N3.frac (1053232748774832287809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082F02AtanDown ^ 2) = (q11EdgeS002G002082F02AtanDown * q11EdgeS002G002082F02AtanDown) := pow_two q11EdgeS002G002082F02AtanDown
  have hBridge8 : (q11EdgeS002G002082F02AtanDown ^ 2) = N3.frac (1053232748774832287809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082F02AtanDown ^ 2)) = N3.frac (-1053232748774832287809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1053232748774832287809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082F02AtanH4 = N3.frac (13288704921021947431177655) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_eb37f68b822898e7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1053232748774832287809 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1053232748774832287809 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G002082F02AtanDown ^ 2)) * q11EdgeS002G002082F02AtanH5) = N3.frac (-1053232748774832287809) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1053232748774832287809 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13288704921021947431177655 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G002082F02AtanDown ^ 2)) * q11EdgeS002G002082F02AtanH5)) = N3.frac (13288704921021947431177655) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13288704921021947431177655 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13288704921021947431177655 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G002082F02AtanDown ^ 2)) * q11EdgeS002G002082F02AtanH5)) = q11EdgeS002G002082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082F02AtanDown ^ 2) 4 1 q11EdgeS002G002082F02AtanH5 q11EdgeS002G002082F02AtanH4 q11EdgeS002G002082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_358b3d633813422f : q11EdgeS002G002082F02AtanH3 = N3.frac (144590689401278009798084223896444297974945933799359) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G002082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082F02AtanH3_exact : hsum (-q11EdgeS002G002082F02AtanDown ^ 2) 3 3 = q11EdgeS002G002082F02AtanH3 := by
  have hBridge1 : q11EdgeS002G002082F02AtanDown = N3.frac (32453547553) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32453547553 : Int) * (32453547553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1053232748774832287809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G002082F02AtanDown * q11EdgeS002G002082F02AtanDown) = N3.frac (1053232748774832287809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082F02AtanDown ^ 2) = (q11EdgeS002G002082F02AtanDown * q11EdgeS002G002082F02AtanDown) := pow_two q11EdgeS002G002082F02AtanDown
  have hBridge8 : (q11EdgeS002G002082F02AtanDown ^ 2) = N3.frac (1053232748774832287809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082F02AtanDown ^ 2)) = N3.frac (-1053232748774832287809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1053232748774832287809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082F02AtanH3 = N3.frac (144590689401278009798084223896444297974945933799359) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_358b3d633813422f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082F02AtanH4 = N3.frac (13288704921021947431177655) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_eb37f68b822898e7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1053232748774832287809 : Int) * (13288704921021947431177655 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-13996099211625586297224934638245852998769707895 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G002082F02AtanDown ^ 2)) * q11EdgeS002G002082F02AtanH4) = N3.frac (-13996099211625586297224934638245852998769707895) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-13996099211625586297224934638245852998769707895 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144590689401278009798084223896444297974945933799359 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G002082F02AtanDown ^ 2)) * q11EdgeS002G002082F02AtanH4)) = N3.frac (144590689401278009798084223896444297974945933799359) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144590689401278009798084223896444297974945933799359 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144590689401278009798084223896444297974945933799359 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G002082F02AtanDown ^ 2)) * q11EdgeS002G002082F02AtanH4)) = q11EdgeS002G002082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082F02AtanDown ^ 2) 3 2 q11EdgeS002G002082F02AtanH4 q11EdgeS002G002082F02AtanH3 q11EdgeS002G002082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c0678f93db71a6cb : q11EdgeS002G002082F02AtanH2 = N3.frac (174809082520741937166149109758513082200683737744466858836998034504006704659) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G002082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082F02AtanH2_exact : hsum (-q11EdgeS002G002082F02AtanDown ^ 2) 2 4 = q11EdgeS002G002082F02AtanH2 := by
  have hBridge1 : q11EdgeS002G002082F02AtanDown = N3.frac (32453547553) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32453547553 : Int) * (32453547553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1053232748774832287809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G002082F02AtanDown * q11EdgeS002G002082F02AtanDown) = N3.frac (1053232748774832287809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082F02AtanDown ^ 2) = (q11EdgeS002G002082F02AtanDown * q11EdgeS002G002082F02AtanDown) := pow_two q11EdgeS002G002082F02AtanDown
  have hBridge8 : (q11EdgeS002G002082F02AtanDown ^ 2) = N3.frac (1053232748774832287809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082F02AtanDown ^ 2)) = N3.frac (-1053232748774832287809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1053232748774832287809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082F02AtanH2 = N3.frac (174809082520741937166149109758513082200683737744466858836998034504006704659) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c0678f93db71a6cb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082F02AtanH3 = N3.frac (144590689401278009798084223896444297974945933799359) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_358b3d633813422f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1053232748774832287809 : Int) * (144590689401278009798084223896444297974945933799359 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-21755378463622292519468563007170173247433609243883603408195884792530633 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G002082F02AtanDown ^ 2)) * q11EdgeS002G002082F02AtanH3) = N3.frac (-21755378463622292519468563007170173247433609243883603408195884792530633) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-21755378463622292519468563007170173247433609243883603408195884792530633 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174809082520741937166149109758513082200683737744466858836998034504006704659 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G002082F02AtanDown ^ 2)) * q11EdgeS002G002082F02AtanH3)) = N3.frac (174809082520741937166149109758513082200683737744466858836998034504006704659) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174809082520741937166149109758513082200683737744466858836998034504006704659 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174809082520741937166149109758513082200683737744466858836998034504006704659 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G002082F02AtanDown ^ 2)) * q11EdgeS002G002082F02AtanH3)) = q11EdgeS002G002082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082F02AtanDown ^ 2) 2 3 q11EdgeS002G002082F02AtanH3 q11EdgeS002G002082F02AtanH2 q11EdgeS002G002082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5bc08727255ea6bb : q11EdgeS002G002082F02AtanH1 = N3.frac (352253746276456036076358896210656848718621452829268579032753439145051349919158891945308736395332909) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G002082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082F02AtanH1_exact : hsum (-q11EdgeS002G002082F02AtanDown ^ 2) 1 5 = q11EdgeS002G002082F02AtanH1 := by
  have hBridge1 : q11EdgeS002G002082F02AtanDown = N3.frac (32453547553) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32453547553 : Int) * (32453547553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1053232748774832287809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G002082F02AtanDown * q11EdgeS002G002082F02AtanDown) = N3.frac (1053232748774832287809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082F02AtanDown ^ 2) = (q11EdgeS002G002082F02AtanDown * q11EdgeS002G002082F02AtanDown) := pow_two q11EdgeS002G002082F02AtanDown
  have hBridge8 : (q11EdgeS002G002082F02AtanDown ^ 2) = N3.frac (1053232748774832287809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082F02AtanDown ^ 2)) = N3.frac (-1053232748774832287809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1053232748774832287809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082F02AtanH1 = N3.frac (352253746276456036076358896210656848718621452829268579032753439145051349919158891945308736395332909) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5bc08727255ea6bb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082F02AtanH2 = N3.frac (174809082520741937166149109758513082200683737744466858836998034504006704659) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c0678f93db71a6cb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-1053232748774832287809 : Int) * (174809082520741937166149109758513082200683737744466858836998034504006704659 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-184114650494127518819685307319250190824793359579128008508426145614904834646798808480007949202131 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G002082F02AtanDown ^ 2)) * q11EdgeS002G002082F02AtanH2) = N3.frac (-184114650494127518819685307319250190824793359579128008508426145614904834646798808480007949202131) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-184114650494127518819685307319250190824793359579128008508426145614904834646798808480007949202131 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (352253746276456036076358896210656848718621452829268579032753439145051349919158891945308736395332909 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G002082F02AtanDown ^ 2)) * q11EdgeS002G002082F02AtanH2)) = N3.frac (352253746276456036076358896210656848718621452829268579032753439145051349919158891945308736395332909) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (352253746276456036076358896210656848718621452829268579032753439145051349919158891945308736395332909 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (352253746276456036076358896210656848718621452829268579032753439145051349919158891945308736395332909 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G002082F02AtanDown ^ 2)) * q11EdgeS002G002082F02AtanH2)) = q11EdgeS002G002082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082F02AtanDown ^ 2) 1 4 q11EdgeS002G002082F02AtanH2 q11EdgeS002G002082F02AtanH1 q11EdgeS002G002082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_11d94d1f261d2da7 : q11EdgeS002G002082F02AtanH0 = N3.frac (1277842684471562767744985422077975028290173960272031232060455329851935312818862553049603611596079193475925135492759352014739) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G002082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082F02AtanH0_exact : hsum (-q11EdgeS002G002082F02AtanDown ^ 2) 0 6 = q11EdgeS002G002082F02AtanH0 := by
  have hBridge1 : q11EdgeS002G002082F02AtanDown = N3.frac (32453547553) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32453547553 : Int) * (32453547553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1053232748774832287809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G002082F02AtanDown * q11EdgeS002G002082F02AtanDown) = N3.frac (1053232748774832287809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082F02AtanDown ^ 2) = (q11EdgeS002G002082F02AtanDown * q11EdgeS002G002082F02AtanDown) := pow_two q11EdgeS002G002082F02AtanDown
  have hBridge8 : (q11EdgeS002G002082F02AtanDown ^ 2) = N3.frac (1053232748774832287809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082F02AtanDown ^ 2)) = N3.frac (-1053232748774832287809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1053232748774832287809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082F02AtanH0 = N3.frac (1277842684471562767744985422077975028290173960272031232060455329851935312818862553049603611596079193475925135492759352014739) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_11d94d1f261d2da7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082F02AtanH1 = N3.frac (352253746276456036076358896210656848718621452829268579032753439145051349919158891945308736395332909) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5bc08727255ea6bb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-1053232748774832287809 : Int) * (352253746276456036076358896210656848718621452829268579032753439145051349919158891945308736395332909 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-371005181456984134694568063515849503030407178434406790721051635685260079473838292070838277589033084846934633750657206381 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G002082F02AtanDown ^ 2)) * q11EdgeS002G002082F02AtanH1) = N3.frac (-371005181456984134694568063515849503030407178434406790721051635685260079473838292070838277589033084846934633750657206381) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-371005181456984134694568063515849503030407178434406790721051635685260079473838292070838277589033084846934633750657206381 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1277842684471562767744985422077975028290173960272031232060455329851935312818862553049603611596079193475925135492759352014739 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G002082F02AtanDown ^ 2)) * q11EdgeS002G002082F02AtanH1)) = N3.frac (1277842684471562767744985422077975028290173960272031232060455329851935312818862553049603611596079193475925135492759352014739) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1277842684471562767744985422077975028290173960272031232060455329851935312818862553049603611596079193475925135492759352014739 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1277842684471562767744985422077975028290173960272031232060455329851935312818862553049603611596079193475925135492759352014739 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G002082F02AtanDown ^ 2)) * q11EdgeS002G002082F02AtanH1)) = q11EdgeS002G002082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082F02AtanDown ^ 2) 0 5 q11EdgeS002G002082F02AtanH1 q11EdgeS002G002082F02AtanH0 q11EdgeS002G002082F02AtanH1_exact hBridge33
theorem q11EdgeS002G002082F02AtanP0_exact : (q11EdgeS002G002082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G002082F02AtanP0 := by
  have hBridge1 : q11EdgeS002G002082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G002082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fee380db818aafc0 : q11EdgeS002G002082F02AtanP1 = N3.frac (1053232748774832287809) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G002082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082F02AtanP1_exact : (q11EdgeS002G002082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G002082F02AtanP1 := by
  have hBridge1 : q11EdgeS002G002082F02AtanP1 = N3.frac (1053232748774832287809) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fee380db818aafc0
  have hBridge2 : q11EdgeS002G002082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G002082F02AtanDown = N3.frac (32453547553) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32453547553 : Int) * (32453547553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1053232748774832287809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G002082F02AtanDown * q11EdgeS002G002082F02AtanDown) = N3.frac (1053232748774832287809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082F02AtanDown ^ 2) = (q11EdgeS002G002082F02AtanDown * q11EdgeS002G002082F02AtanDown) := pow_two q11EdgeS002G002082F02AtanDown
  have hBridge10 : (q11EdgeS002G002082F02AtanDown ^ 2) = N3.frac (1053232748774832287809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1053232748774832287809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1053232748774832287809 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082F02AtanP0 * (q11EdgeS002G002082F02AtanDown ^ 2)) = N3.frac (1053232748774832287809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1053232748774832287809 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1053232748774832287809 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082F02AtanP0 * (q11EdgeS002G002082F02AtanDown ^ 2)) = q11EdgeS002G002082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082F02AtanDown ^ 2) 0 q11EdgeS002G002082F02AtanP0 q11EdgeS002G002082F02AtanP1 q11EdgeS002G002082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_76cedb1f18a92eb4 : q11EdgeS002G002082F02AtanP2 = N3.frac (1109299223091788984056765012495329010020481) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G002082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082F02AtanP2_exact : (q11EdgeS002G002082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G002082F02AtanP2 := by
  have hBridge1 : q11EdgeS002G002082F02AtanP2 = N3.frac (1109299223091788984056765012495329010020481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_76cedb1f18a92eb4
  have hBridge2 : q11EdgeS002G002082F02AtanP1 = N3.frac (1053232748774832287809) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fee380db818aafc0
  have hBridge3 : q11EdgeS002G002082F02AtanDown = N3.frac (32453547553) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32453547553 : Int) * (32453547553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1053232748774832287809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G002082F02AtanDown * q11EdgeS002G002082F02AtanDown) = N3.frac (1053232748774832287809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082F02AtanDown ^ 2) = (q11EdgeS002G002082F02AtanDown * q11EdgeS002G002082F02AtanDown) := pow_two q11EdgeS002G002082F02AtanDown
  have hBridge10 : (q11EdgeS002G002082F02AtanDown ^ 2) = N3.frac (1053232748774832287809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1053232748774832287809 : Int) * (1053232748774832287809 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1109299223091788984056765012495329010020481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082F02AtanP1 * (q11EdgeS002G002082F02AtanDown ^ 2)) = N3.frac (1109299223091788984056765012495329010020481) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1109299223091788984056765012495329010020481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1109299223091788984056765012495329010020481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082F02AtanP1 * (q11EdgeS002G002082F02AtanDown ^ 2)) = q11EdgeS002G002082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082F02AtanDown ^ 2) 1 q11EdgeS002G002082F02AtanP1 q11EdgeS002G002082F02AtanP2 q11EdgeS002G002082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c2eae52ee3a2e339 : q11EdgeS002G002082F02AtanP3 = N3.frac (1168350269950750822807191943020076770943252988672124379176616129) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G002082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082F02AtanP3_exact : (q11EdgeS002G002082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G002082F02AtanP3 := by
  have hBridge1 : q11EdgeS002G002082F02AtanP3 = N3.frac (1168350269950750822807191943020076770943252988672124379176616129) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c2eae52ee3a2e339
  have hBridge2 : q11EdgeS002G002082F02AtanP2 = N3.frac (1109299223091788984056765012495329010020481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_76cedb1f18a92eb4
  have hBridge3 : q11EdgeS002G002082F02AtanDown = N3.frac (32453547553) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32453547553 : Int) * (32453547553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1053232748774832287809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G002082F02AtanDown * q11EdgeS002G002082F02AtanDown) = N3.frac (1053232748774832287809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082F02AtanDown ^ 2) = (q11EdgeS002G002082F02AtanDown * q11EdgeS002G002082F02AtanDown) := pow_two q11EdgeS002G002082F02AtanDown
  have hBridge10 : (q11EdgeS002G002082F02AtanDown ^ 2) = N3.frac (1053232748774832287809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1109299223091788984056765012495329010020481 : Int) * (1053232748774832287809 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1168350269950750822807191943020076770943252988672124379176616129 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082F02AtanP2 * (q11EdgeS002G002082F02AtanDown ^ 2)) = N3.frac (1168350269950750822807191943020076770943252988672124379176616129) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1168350269950750822807191943020076770943252988672124379176616129 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1168350269950750822807191943020076770943252988672124379176616129 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082F02AtanP2 * (q11EdgeS002G002082F02AtanDown ^ 2)) = q11EdgeS002G002082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082F02AtanDown ^ 2) 2 q11EdgeS002G002082F02AtanP2 q11EdgeS002G002082F02AtanP3 q11EdgeS002G002082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_30414f6825e885fd : q11EdgeS002G002082F02AtanP4 = N3.frac (1230544766352046626396682850103480585540766950567132399003480276589413766908039471361) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G002082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082F02AtanP4_exact : (q11EdgeS002G002082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G002082F02AtanP4 := by
  have hBridge1 : q11EdgeS002G002082F02AtanP4 = N3.frac (1230544766352046626396682850103480585540766950567132399003480276589413766908039471361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_30414f6825e885fd
  have hBridge2 : q11EdgeS002G002082F02AtanP3 = N3.frac (1168350269950750822807191943020076770943252988672124379176616129) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c2eae52ee3a2e339
  have hBridge3 : q11EdgeS002G002082F02AtanDown = N3.frac (32453547553) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32453547553 : Int) * (32453547553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1053232748774832287809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G002082F02AtanDown * q11EdgeS002G002082F02AtanDown) = N3.frac (1053232748774832287809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082F02AtanDown ^ 2) = (q11EdgeS002G002082F02AtanDown * q11EdgeS002G002082F02AtanDown) := pow_two q11EdgeS002G002082F02AtanDown
  have hBridge10 : (q11EdgeS002G002082F02AtanDown ^ 2) = N3.frac (1053232748774832287809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1168350269950750822807191943020076770943252988672124379176616129 : Int) * (1053232748774832287809 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1230544766352046626396682850103480585540766950567132399003480276589413766908039471361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082F02AtanP3 * (q11EdgeS002G002082F02AtanDown ^ 2)) = N3.frac (1230544766352046626396682850103480585540766950567132399003480276589413766908039471361) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1230544766352046626396682850103480585540766950567132399003480276589413766908039471361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1230544766352046626396682850103480585540766950567132399003480276589413766908039471361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082F02AtanP3 * (q11EdgeS002G002082F02AtanDown ^ 2)) = q11EdgeS002G002082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082F02AtanDown ^ 2) 3 q11EdgeS002G002082F02AtanP3 q11EdgeS002G002082F02AtanP4 q11EdgeS002G002082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_749b71ac831228b8 : q11EdgeS002G002082F02AtanP5 = N3.frac (1296050046755449820307855266939343004188025515861768396826695600036541583892569448477490209737518564938049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G002082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082F02AtanP5_exact : (q11EdgeS002G002082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G002082F02AtanP5 := by
  have hBridge1 : q11EdgeS002G002082F02AtanP5 = N3.frac (1296050046755449820307855266939343004188025515861768396826695600036541583892569448477490209737518564938049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_749b71ac831228b8
  have hBridge2 : q11EdgeS002G002082F02AtanP4 = N3.frac (1230544766352046626396682850103480585540766950567132399003480276589413766908039471361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_30414f6825e885fd
  have hBridge3 : q11EdgeS002G002082F02AtanDown = N3.frac (32453547553) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32453547553 : Int) * (32453547553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1053232748774832287809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G002082F02AtanDown * q11EdgeS002G002082F02AtanDown) = N3.frac (1053232748774832287809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082F02AtanDown ^ 2) = (q11EdgeS002G002082F02AtanDown * q11EdgeS002G002082F02AtanDown) := pow_two q11EdgeS002G002082F02AtanDown
  have hBridge10 : (q11EdgeS002G002082F02AtanDown ^ 2) = N3.frac (1053232748774832287809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1230544766352046626396682850103480585540766950567132399003480276589413766908039471361 : Int) * (1053232748774832287809 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1296050046755449820307855266939343004188025515861768396826695600036541583892569448477490209737518564938049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082F02AtanP4 * (q11EdgeS002G002082F02AtanDown ^ 2)) = N3.frac (1296050046755449820307855266939343004188025515861768396826695600036541583892569448477490209737518564938049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1296050046755449820307855266939343004188025515861768396826695600036541583892569448477490209737518564938049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1296050046755449820307855266939343004188025515861768396826695600036541583892569448477490209737518564938049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082F02AtanP4 * (q11EdgeS002G002082F02AtanDown ^ 2)) = q11EdgeS002G002082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082F02AtanDown ^ 2) 4 q11EdgeS002G002082F02AtanP4 q11EdgeS002G002082F02AtanP5 q11EdgeS002G002082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_cfc7e244253349ce : q11EdgeS002G002082F02AtanP6 = N3.frac (1365042353293992321061435210592831226792191163931594795586976511695718320281390996448435519184174127900038557082211039022944641) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G002082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082F02AtanP6_exact : (q11EdgeS002G002082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G002082F02AtanP6 := by
  have hBridge1 : q11EdgeS002G002082F02AtanP6 = N3.frac (1365042353293992321061435210592831226792191163931594795586976511695718320281390996448435519184174127900038557082211039022944641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_cfc7e244253349ce
  have hBridge2 : q11EdgeS002G002082F02AtanP5 = N3.frac (1296050046755449820307855266939343004188025515861768396826695600036541583892569448477490209737518564938049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_749b71ac831228b8
  have hBridge3 : q11EdgeS002G002082F02AtanDown = N3.frac (32453547553) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32453547553 : Int) * (32453547553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1053232748774832287809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G002082F02AtanDown * q11EdgeS002G002082F02AtanDown) = N3.frac (1053232748774832287809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082F02AtanDown ^ 2) = (q11EdgeS002G002082F02AtanDown * q11EdgeS002G002082F02AtanDown) := pow_two q11EdgeS002G002082F02AtanDown
  have hBridge10 : (q11EdgeS002G002082F02AtanDown ^ 2) = N3.frac (1053232748774832287809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1296050046755449820307855266939343004188025515861768396826695600036541583892569448477490209737518564938049 : Int) * (1053232748774832287809 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1365042353293992321061435210592831226792191163931594795586976511695718320281390996448435519184174127900038557082211039022944641 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082F02AtanP5 * (q11EdgeS002G002082F02AtanDown ^ 2)) = N3.frac (1365042353293992321061435210592831226792191163931594795586976511695718320281390996448435519184174127900038557082211039022944641) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1365042353293992321061435210592831226792191163931594795586976511695718320281390996448435519184174127900038557082211039022944641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1365042353293992321061435210592831226792191163931594795586976511695718320281390996448435519184174127900038557082211039022944641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082F02AtanP5 * (q11EdgeS002G002082F02AtanDown ^ 2)) = q11EdgeS002G002082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082F02AtanDown ^ 2) 5 q11EdgeS002G002082F02AtanP5 q11EdgeS002G002082F02AtanP6 q11EdgeS002G002082F02AtanP5_exact hBridge19
def q11EdgeS002G002082F02AtanSeries : QI := ⟨((651752301798783480669952453128631063320143354223491678546394465144641370902648500536001917121378602574127251218943752429460501391176814066588951712575804886961 : Rat) / (6435 * 2 ^ 520)), ((651752301818871932635093325392812391414838669131972894958651221052263271774169931877420053508860725321123924725312099167814596298882052266544717667653995507791 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS002G002082F02AtanShifted : QI := ⟨((651752301798783480669952453128631063320143354223491678546394465144641370902648500536001917121378602574127251218943752429460501391176814066588951712575804886961 : Rat) / (6435 * 2 ^ 520)), ((651752301818871932635093325392812391414838669131972894958651221052263271774169931877420053508860725321123924725312099167814596298882052266544717667653995507791 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS002G002082F02AtanPositive : QI := ⟨((649322325052233659907716212249690992583761211774256646180634727103001238000718764380632878787426391921662109707145863584977021692022231104360796858621061783238687329784249901 : Rat) / (122737884521484375 * 2 ^ 520)), ((649322325052616816723732949322092659451674775388409614201933684857111141844506050418861210588848356843337188132086153976737873539045540554579530950132285235390267848127857107 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS002G002082F02AtanValue : QI := ⟨((1694664698359 : Rat) / 1099511627776), ((1694664698361 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_eee824221baa5315 : q11EdgeS002G002082F02AtanSeries.lo = N3.frac (651752301798783480669952453128631063320143354223491678546394465144641370902648500536001917121378602574127251218943752429460501391176814066588951712575804886961) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G002082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1a1a2052c26c5c3b : q11EdgeS002G002082F02AtanSeries.hi = N3.frac (651752301818871932635093325392812391414838669131972894958651221052263271774169931877420053508860725321123924725312099167814596298882052266544717667653995507791) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G002082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082F02AtanSeries_exact : atser q11EdgeS002G002082F02AtanRatio = q11EdgeS002G002082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G002082F02AtanRatio q11EdgeS002G002082F02AtanDown q11EdgeS002G002082F02AtanUp q11EdgeS002G002082F02AtanH0 q11EdgeS002G002082F02AtanP6 q11EdgeS002G002082F02AtanSeries
    q11EdgeS002G002082F02AtanDown_exact q11EdgeS002G002082F02AtanUp_exact q11EdgeS002G002082F02AtanH0_exact q11EdgeS002G002082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082F02AtanDown = N3.frac (32453547553) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G002082F02AtanUp = N3.frac (16226773777) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G002082F02AtanH0 = N3.frac (1277842684471562767744985422077975028290173960272031232060455329851935312818862553049603611596079193475925135492759352014739) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_11d94d1f261d2da7
  have hBridge7 : q11EdgeS002G002082F02AtanP6 = N3.frac (1365042353293992321061435210592831226792191163931594795586976511695718320281390996448435519184174127900038557082211039022944641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_cfc7e244253349ce
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (32453547553 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32453547553 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G002082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (32453547553 : Int) * (1277842684471562767744985422077975028290173960272031232060455329851935312818862553049603611596079193475925135492759352014739 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (41470528325751036959236178972699338654561680902330698405575165218182083123646886340766295976733898333824823745382233717795798493383667 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G002082F02AtanDown * q11EdgeS002G002082F02AtanH0) = N3.frac (41470528325751036959236178972699338654561680902330698405575165218182083123646886340766295976733898333824823745382233717795798493383667) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (32453547553 : Int) * (1365042353293992321061435210592831226792191163931594795586976511695718320281390996448435519184174127900038557082211039022944641 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (44300466924485605980784131041403017539603703587720430137709256769811055173745407044225356234297838824836205342801040885312672564780013473 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G002082F02AtanDown * q11EdgeS002G002082F02AtanP6) = N3.frac (44300466924485605980784131041403017539603703587720430137709256769811055173745407044225356234297838824836205342801040885312672564780013473) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (44300466924485605980784131041403017539603703587720430137709256769811055173745407044225356234297838824836205342801040885312672564780013473 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (44300466924485605980784131041403017539603703587720430137709256769811055173745407044225356234297838824836205342801040885312672564780013473 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G002082F02AtanDown * q11EdgeS002G002082F02AtanP6) / (13 : Rat)) = N3.frac (44300466924485605980784131041403017539603703587720430137709256769811055173745407044225356234297838824836205342801040885312672564780013473) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((41470528325751036959236178972699338654561680902330698405575165218182083123646886340766295976733898333824823745382233717795798493383667 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (44300466924485605980784131041403017539603703587720430137709256769811055173745407044225356234297838824836205342801040885312672564780013473 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (651752301798783480669952453128631063320143354223491678546394465144641370902648500536001917121378602574127251218943752429460501391176814066588951712575804886961 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G002082F02AtanDown * q11EdgeS002G002082F02AtanH0) - ((q11EdgeS002G002082F02AtanDown * q11EdgeS002G002082F02AtanP6) / (13 : Rat))) = N3.frac (651752301798783480669952453128631063320143354223491678546394465144641370902648500536001917121378602574127251218943752429460501391176814066588951712575804886961) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((41470528325751036959236178972699338654561680902330698405575165218182083123646886340766295976733898333824823745382233717795798493383667 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (44300466924485605980784131041403017539603703587720430137709256769811055173745407044225356234297838824836205342801040885312672564780013473 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (651752301798783480713809915383871813241119643954480665910602131696484596738980664738114861743386555547910353890898612866048344680549844543048497551708018225231 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G002082F02AtanDown * q11EdgeS002G002082F02AtanH0) + ((q11EdgeS002G002082F02AtanDown * q11EdgeS002G002082F02AtanP6) / (13 : Rat))) = N3.frac (651752301798783480713809915383871813241119643954480665910602131696484596738980664738114861743386555547910353890898612866048344680549844543048497551708018225231) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((16226773777 : Int) * 1099511627776 - (32453547553 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G002082F02AtanUp - q11EdgeS002G002082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((651752301798783480713809915383871813241119643954480665910602131696484596738980664738114861743386555547910353890898612866048344680549844543048497551708018225231 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (651752301818871932635093325392812391414838669131972894958651221052263271774169931877420053508860725321123924725312099167814596298882052266544717667653995507791 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G002082F02AtanDown * q11EdgeS002G002082F02AtanH0) + ((q11EdgeS002G002082F02AtanDown * q11EdgeS002G002082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G002082F02AtanUp - q11EdgeS002G002082F02AtanDown)) = N3.frac (651752301818871932635093325392812391414838669131972894958651221052263271774169931877420053508860725321123924725312099167814596298882052266544717667653995507791) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G002082F02AtanSeries.lo = N3.frac (651752301798783480669952453128631063320143354223491678546394465144641370902648500536001917121378602574127251218943752429460501391176814066588951712575804886961) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eee824221baa5315
  have hBridge52 : q11EdgeS002G002082F02AtanSeries.hi = N3.frac (651752301818871932635093325392812391414838669131972894958651221052263271774169931877420053508860725321123924725312099167814596298882052266544717667653995507791) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1a1a2052c26c5c3b
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (651752301798783480669952453128631063320143354223491678546394465144641370902648500536001917121378602574127251218943752429460501391176814066588951712575804886961 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (651752301798783480669952453128631063320143354223491678546394465144641370902648500536001917121378602574127251218943752429460501391176814066588951712575804886961 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G002082F02AtanDown * q11EdgeS002G002082F02AtanH0) - ((q11EdgeS002G002082F02AtanDown * q11EdgeS002G002082F02AtanP6) / (13 : Rat))) = q11EdgeS002G002082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (651752301818871932635093325392812391414838669131972894958651221052263271774169931877420053508860725321123924725312099167814596298882052266544717667653995507791 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (651752301818871932635093325392812391414838669131972894958651221052263271774169931877420053508860725321123924725312099167814596298882052266544717667653995507791 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G002082F02AtanDown * q11EdgeS002G002082F02AtanH0) + ((q11EdgeS002G002082F02AtanDown * q11EdgeS002G002082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G002082F02AtanUp - q11EdgeS002G002082F02AtanDown)) = q11EdgeS002G002082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2594601e184bd4b1 : q11EdgeS002G002082F02AtanShifted.lo = N3.frac (651752301798783480669952453128631063320143354223491678546394465144641370902648500536001917121378602574127251218943752429460501391176814066588951712575804886961) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G002082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_aaef09d3540842cb : q11EdgeS002G002082F02AtanShifted.hi = N3.frac (651752301818871932635093325392812391414838669131972894958651221052263271774169931877420053508860725321123924725312099167814596298882052266544717667653995507791) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G002082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082F02AtanShifted_exact : atanS q11EdgeS002G002082F02AtanReduced = q11EdgeS002G002082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G002082F02AtanReduced q11EdgeS002G002082F02AtanRatio q11EdgeS002G002082F02AtanIndex q11EdgeS002G002082F02AtanSeries q11EdgeS002G002082F02AtanShifted
    q11EdgeS002G002082F02AtanIndex_exact q11EdgeS002G002082F02AtanRatio_exact q11EdgeS002G002082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082F02AtanSeries.lo = N3.frac (651752301798783480669952453128631063320143354223491678546394465144641370902648500536001917121378602574127251218943752429460501391176814066588951712575804886961) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eee824221baa5315
  have hBridge5 : q11EdgeS002G002082F02AtanSeries.hi = N3.frac (651752301818871932635093325392812391414838669131972894958651221052263271774169931877420053508860725321123924725312099167814596298882052266544717667653995507791) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1a1a2052c26c5c3b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (651752301798783480669952453128631063320143354223491678546394465144641370902648500536001917121378602574127251218943752429460501391176814066588951712575804886961 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (651752301798783480669952453128631063320143354223491678546394465144641370902648500536001917121378602574127251218943752429460501391176814066588951712575804886961 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G002082F02AtanSeries.lo) = N3.frac (651752301798783480669952453128631063320143354223491678546394465144641370902648500536001917121378602574127251218943752429460501391176814066588951712575804886961) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (651752301818871932635093325392812391414838669131972894958651221052263271774169931877420053508860725321123924725312099167814596298882052266544717667653995507791 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (651752301818871932635093325392812391414838669131972894958651221052263271774169931877420053508860725321123924725312099167814596298882052266544717667653995507791 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G002082F02AtanSeries.hi) = N3.frac (651752301818871932635093325392812391414838669131972894958651221052263271774169931877420053508860725321123924725312099167814596298882052266544717667653995507791) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G002082F02AtanShifted.lo = N3.frac (651752301798783480669952453128631063320143354223491678546394465144641370902648500536001917121378602574127251218943752429460501391176814066588951712575804886961) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2594601e184bd4b1
  have hBridge17 : q11EdgeS002G002082F02AtanShifted.hi = N3.frac (651752301818871932635093325392812391414838669131972894958651221052263271774169931877420053508860725321123924725312099167814596298882052266544717667653995507791) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aaef09d3540842cb
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (651752301798783480669952453128631063320143354223491678546394465144641370902648500536001917121378602574127251218943752429460501391176814066588951712575804886961 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (651752301798783480669952453128631063320143354223491678546394465144641370902648500536001917121378602574127251218943752429460501391176814066588951712575804886961 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G002082F02AtanSeries.lo) = q11EdgeS002G002082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (651752301818871932635093325392812391414838669131972894958651221052263271774169931877420053508860725321123924725312099167814596298882052266544717667653995507791 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (651752301818871932635093325392812391414838669131972894958651221052263271774169931877420053508860725321123924725312099167814596298882052266544717667653995507791 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G002082F02AtanSeries.hi) = q11EdgeS002G002082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G002082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_9fa82d7849b3bdc7 : q11EdgeS002G002082F02AtanPositive.lo = N3.frac (649322325052233659907716212249690992583761211774256646180634727103001238000718764380632878787426391921662109707145863584977021692022231104360796858621061783238687329784249901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G002082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_27feccfe3ff1bced : q11EdgeS002G002082F02AtanPositive.hi = N3.frac (649322325052616816723732949322092659451674775388409614201933684857111141844506050418861210588848356843337188132086153976737873539045540554579530950132285235390267848127857107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G002082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082F02AtanPositive_exact : atanP q11EdgeS002G002082F02AtanMagnitude = q11EdgeS002G002082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G002082F02AtanMagnitude q11EdgeS002G002082F02AtanReduced q11EdgeS002G002082F02AtanShifted q11EdgeS002G002082F02AtanPositive
    q11EdgeS002G002082F02AtanReduced_exact q11EdgeS002G002082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082F02AtanMagnitude = N3.frac (983166726654768038669) (29019473110000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (29019473110000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29019473109999999999 rfl
  have hInt7 : (1 : Int) * 29019473110000000000 < (983166726654768038669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 954147253544768038668 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G002082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G002082F02AtanShifted.lo = N3.frac (651752301798783480669952453128631063320143354223491678546394465144641370902648500536001917121378602574127251218943752429460501391176814066588951712575804886961) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2594601e184bd4b1
  have hBridge24 : q11EdgeS002G002082F02AtanShifted.hi = N3.frac (651752301818871932635093325392812391414838669131972894958651221052263271774169931877420053508860725321123924725312099167814596298882052266544717667653995507791) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aaef09d3540842cb
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (651752301818871932635093325392812391414838669131972894958651221052263271774169931877420053508860725321123924725312099167814596298882052266544717667653995507791 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (649322325052233659907716212249690992583761211774256646180634727103001238000718764380632878787426391921662109707145863584977021692022231104360796858621061783238687329784249901 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G002082F02AtanShifted.hi) = N3.frac (649322325052233659907716212249690992583761211774256646180634727103001238000718764380632878787426391921662109707145863584977021692022231104360796858621061783238687329784249901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (651752301798783480669952453128631063320143354223491678546394465144641370902648500536001917121378602574127251218943752429460501391176814066588951712575804886961 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (649322325052616816723732949322092659451674775388409614201933684857111141844506050418861210588848356843337188132086153976737873539045540554579530950132285235390267848127857107 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G002082F02AtanShifted.lo) = N3.frac (649322325052616816723732949322092659451674775388409614201933684857111141844506050418861210588848356843337188132086153976737873539045540554579530950132285235390267848127857107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G002082F02AtanPositive.lo = N3.frac (649322325052233659907716212249690992583761211774256646180634727103001238000718764380632878787426391921662109707145863584977021692022231104360796858621061783238687329784249901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9fa82d7849b3bdc7
  have hBridge46 : q11EdgeS002G002082F02AtanPositive.hi = N3.frac (649322325052616816723732949322092659451674775388409614201933684857111141844506050418861210588848356843337188132086153976737873539045540554579530950132285235390267848127857107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_27feccfe3ff1bced
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (649322325052233659907716212249690992583761211774256646180634727103001238000718764380632878787426391921662109707145863584977021692022231104360796858621061783238687329784249901 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (649322325052233659907716212249690992583761211774256646180634727103001238000718764380632878787426391921662109707145863584977021692022231104360796858621061783238687329784249901 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G002082F02AtanShifted.hi) = q11EdgeS002G002082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (649322325052616816723732949322092659451674775388409614201933684857111141844506050418861210588848356843337188132086153976737873539045540554579530950132285235390267848127857107 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (649322325052616816723732949322092659451674775388409614201933684857111141844506050418861210588848356843337188132086153976737873539045540554579530950132285235390267848127857107 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G002082F02AtanShifted.lo) = q11EdgeS002G002082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G002082F02AtanValue_exact : atanI q11EdgeS002G002082F02AtanArgument = q11EdgeS002G002082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G002082F02AtanArgument q11EdgeS002G002082F02AtanMagnitude q11EdgeS002G002082F02AtanPositive q11EdgeS002G002082F02AtanValue
    q11EdgeS002G002082F02AtanMagnitude_exact q11EdgeS002G002082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082F02AtanArgument = N3.frac (983166726654768038669) (29019473110000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (29019473110000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29019473109999999999 rfl
  have hInt7 : (0 : Int) * 29019473110000000000 ≤ (983166726654768038669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 983166726654768038669 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G002082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G002082F02AtanPositive.lo = N3.frac (649322325052233659907716212249690992583761211774256646180634727103001238000718764380632878787426391921662109707145863584977021692022231104360796858621061783238687329784249901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9fa82d7849b3bdc7
  have hBridge10 : q11EdgeS002G002082F02AtanPositive.hi = N3.frac (649322325052616816723732949322092659451674775388409614201933684857111141844506050418861210588848356843337188132086153976737873539045540554579530950132285235390267848127857107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_27feccfe3ff1bced
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1694664698359 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (649322325052233659907716212249690992583761211774256646180634727103001238000718764380632878787426391921662109707145863584977021692022231104360796858621061783238687329784249901 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 367506460350146829373684230989651254265755640580402436146529824400847780013995165824620651522612886759817714430050377262814156985283355130210816140760638308587535535676850176 rfl
  have hInt13 : (649322325052233659907716212249690992583761211774256646180634727103001238000718764380632878787426391921662109707145863584977021692022231104360796858621061783238687329784249901 : Int) * 1099511627776 < ((1694664698359 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 53778910886086629297013282992060756624526190745340002259969774673124639583286449388856209359730978265501401817166603876072103932172094955752565359992052891412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS002G002082F02AtanPositive.lo) = N3.frac (1694664698359) 1099511627776 := root129_rdn_cert (1694664698359 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1694664698361 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (649322325052616816723732949322092659451674775388409614201933684857111141844506050418861210588848356843337188132086153976737873539045540554579530950132285235390267848127857107 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 367506463585945297639548220643269157641729269814750875893667754612273457002464812753634833111606845313055522433940349356903009892391865251857276288458292323696921888300204031 rfl
  have hInt17 : (649322325052616816723732949322092659451674775388409614201933684857111141844506050418861210588848356843337188132086153976737873539045540554579530950132285235390267848127857107 : Int) * 1099511627776 ≤ (1694664698361 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 53778907650288161031149293338442853248552561510991562512831844461698962594816802459842027770737019712263593813276631781983251025063584834106105212294398876303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS002G002082F02AtanPositive.hi) = N3.frac (1694664698361) 1099511627776 := root129_rup_cert (1694664698361 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G002082F02AtanValue.lo = N3.frac (1694664698359) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G002082F02AtanValue.hi = N3.frac (1694664698361) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1694664698359 : Int) * 1099511627776 = (1694664698359 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G002082F02AtanPositive.lo) = q11EdgeS002G002082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1694664698361 : Int) * 1099511627776 = (1694664698361 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G002082F02AtanPositive.hi) = q11EdgeS002G002082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G002082F02 : EV := ⟨⟨((3415141596459 : Rat) / 1099511627776), ((853785399145 : Rat) / 274877906944)⟩, ⟨((3494006390275 : Rat) / 2199023255552), ((873501597581 : Rat) / 549755813888)⟩, ⟨((1694664698359 : Rat) / 1099511627776), ((1694664698361 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G002082F02AtU_exact : edge q11EdgeS002G002082F02U q11EdgeS002G002082Y = q11EdgeS002G002082F02 := by
  refine q11Edge082_exact q11EdgeS002G002082F02U q11EdgeS002G002082Y q11EdgeS002G002082F02LogArgument q11EdgeS002G002082F02AtanArgument q11EdgeS002G002082F02LogValue q11EdgeS002G002082F02AtanValue q11EdgeS002G002082F02
    q11EdgeS002G002082F02LogArgument_exact q11EdgeS002G002082F02AtanArgument_exact q11EdgeS002G002082F02LogValue_exact q11EdgeS002G002082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082F02U = N3.frac (983166726654768038669) (200802930740815405000) := rfl
  have hBridge5 : q11EdgeS002G002082Y = N3.frac (5803894622000000) (40160586148163081) := rfl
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
  have hInt17 : 0 < (200802930740815405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200802930740815404999 rfl
  have hInt18 : (0 : Int) * 200802930740815405000 ≤ (983166726654768038669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 983166726654768038669 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G002082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40160586148163081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40160586148163080 rfl
  have hInt22 : (0 : Int) * 40160586148163081 ≤ (5803894622000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5803894622000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G002082F02LogValue.lo = N3.frac (3494006390275) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G002082F02LogValue.hi = N3.frac (873501597581) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3494006390275 : Int) * (2199023255552 : Int) = (3494006390275 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082F02LogValue.lo) = N3.frac (3494006390275) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (873501597581 : Int) * (549755813888 : Int) = (873501597581 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082F02LogValue.hi) = N3.frac (873501597581) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G002082F02AtanValue.lo = N3.frac (1694664698359) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G002082F02AtanValue.hi = N3.frac (1694664698361) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3494006390275 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1294983134723 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082F02LogValue.lo) - (1 : Rat)) = N3.frac (1294983134723) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (441570314482050671026173378560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (983166726654768038669 : Int) * (1294983134723 : Int) * (441570314482050671026173378560000 : Int) = (1273184329638742394130012100603687 : Int) * 200802930740815405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G002082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082F02LogValue.lo) - (1 : Rat))) = N3.frac (1273184329638742394130012100603687) (441570314482050671026173378560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40160586148163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (344976808189102086739197952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5803894622000000 : Int) * (1694664698359 : Int) * (344976808189102086739197952 : Int) = (76841057257023846291390625 : Int) * 40160586148163081 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G002082Y * q11EdgeS002G002082F02AtanValue.lo) = N3.frac (76841057257023846291390625) (344976808189102086739197952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (441570314482050671026173378560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (344976808189102086739197952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (441570314482050671026173378560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1273184329638742394130012100603687 : Int) * 344976808189102086739197952 + (76841057257023846291390625 : Int) * 441570314482050671026173378560000) * (441570314482050671026173378560000 : Int) = (1371540882927732917382992100603687 : Int) * 441570314482050671026173378560000 * 344976808189102086739197952 := rfl
  have hBridge57 : ((q11EdgeS002G002082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082F02AtanValue.lo)) = N3.frac (1371540882927732917382992100603687) (441570314482050671026173378560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((873501597581 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (323745783693 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082F02LogValue.hi) - (1 : Rat)) = N3.frac (323745783693) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (110392578620512667756543344640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (983166726654768038669 : Int) * (323745783693 : Int) * (110392578620512667756543344640000 : Int) = (318296082421729390934023933624617 : Int) * 200802930740815405000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G002082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082F02LogValue.hi) - (1 : Rat))) = N3.frac (318296082421729390934023933624617) (110392578620512667756543344640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40160586148163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (344976808189102086739197952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5803894622000000 : Int) * (1694664698361 : Int) * (344976808189102086739197952 : Int) = (76841057257114532144859375 : Int) * 40160586148163081 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G002082Y * q11EdgeS002G002082F02AtanValue.hi) = N3.frac (76841057257114532144859375) (344976808189102086739197952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (110392578620512667756543344640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (344976808189102086739197952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (110392578620512667756543344640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((318296082421729390934023933624617 : Int) * 344976808189102086739197952 + (76841057257114532144859375 : Int) * 110392578620512667756543344640000) * (110392578620512667756543344640000 : Int) = (342885220744006041220378933624617 : Int) * 110392578620512667756543344640000 * 344976808189102086739197952 := rfl
  have hBridge77 : ((q11EdgeS002G002082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082F02AtanValue.hi)) = N3.frac (342885220744006041220378933624617) (110392578620512667756543344640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (441570314482050671026173378560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3415141596459 : Int) * 441570314482050671026173378560000 ≤ (1371540882927732917382992100603687 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70652216693002722985283118170112 rfl
  have hInt80 : (1371540882927732917382992100603687 : Int) * 1099511627776 < ((3415141596459 : Int)+1) * 441570314482050671026173378560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 370918097789047948040890260389887 rfl
  have hBridge81 : (rdn ((q11EdgeS002G002082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082F02AtanValue.lo))) = N3.frac (3415141596459) 1099511627776 := root129_rdn_cert (3415141596459 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (110392578620512667756543344640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3415141596580 : Int)-1) * 110392578620512667756543344640000 < (342885220744006041220378933624617 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44750655820582765075455428001791 rfl
  have hInt84 : (342885220744006041220378933624617 : Int) * 1099511627776 ≤ (3415141596580 : Int) * 110392578620512667756543344640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65641922799929902681087916638208 rfl
  have hBridge85 : (rup ((q11EdgeS002G002082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082F02AtanValue.hi))) = N3.frac (3415141596580) 1099511627776 := root129_rup_cert (3415141596580 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G002082F02.g.lo = N3.frac (3415141596459) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3415141596459 : Int) * 1099511627776 = (3415141596459 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G002082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082F02AtanValue.lo))) = q11EdgeS002G002082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G002082F02.g.hi = N3.frac (853785399145) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3415141596580 : Int) * 274877906944 = (853785399145 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G002082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082F02AtanValue.hi))) = q11EdgeS002G002082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G002082F02.l.lo = N3.frac (3494006390275) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3494006390275 : Int) * 2199023255552 = (3494006390275 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082F02LogValue.lo) = q11EdgeS002G002082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G002082F02.l.hi = N3.frac (873501597581) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (873501597581 : Int) * 549755813888 = (873501597581 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082F02LogValue.hi) = q11EdgeS002G002082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G002082F02.a.lo = N3.frac (1694664698359) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1694664698359 : Int) * 1099511627776 = (1694664698359 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G002082F02AtanValue.lo = q11EdgeS002G002082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G002082F02.a.hi = N3.frac (1694664698361) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1694664698361 : Int) * 1099511627776 = (1694664698361 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G002082F02AtanValue.hi = q11EdgeS002G002082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G002082F02_exact : edge (q11EdgeS002G002082X + frequencyEdge 2) q11EdgeS002G002082Y = q11EdgeS002G002082F02 := by
  rw [q11EdgeS002G002082F02U_exact]
  exact q11EdgeS002G002082F02AtU_exact

end Li2Lean.P0.Q11Data
end
