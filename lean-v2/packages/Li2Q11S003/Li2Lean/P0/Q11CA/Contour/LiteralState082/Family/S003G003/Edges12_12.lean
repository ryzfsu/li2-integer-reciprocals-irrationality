/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G003.Coordinates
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
def q11EdgeS003G003082F03U : Rat := ((1855199001630985562469 : Rat) / 315320765905721405000)
def q11EdgeS003G003082F03LogArgument : Rat := ((3446385953929541077911622816982320301375961 : Rat) / 99427185411370758423280913475174025000000)
def q11EdgeS003G003082F03AtanArgument : Rat := ((618399667210328520823 : Rat) / 22663279837500000000)
theorem q11EdgeS003G003082F03U_exact : q11EdgeS003G003082X + frequencyEdge 3 = q11EdgeS003G003082F03U := by
  have hBridge1 : q11EdgeS003G003082X = N3.frac (751576320960960644969) (315320765905721405000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751576320960960644969 : Int) * 2 + (7 : Int) * 315320765905721405000) * (315320765905721405000 : Int) = (1855199001630985562469 : Int) * 315320765905721405000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G003082X + frequencyEdge 3) = N3.frac (1855199001630985562469) (315320765905721405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G003082F03U = N3.frac (1855199001630985562469) (315320765905721405000) := rfl
  have hInt9 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1855199001630985562469 : Int) * 315320765905721405000 = (1855199001630985562469 : Int) * 315320765905721405000 := rfl
  have hBridge12 : (q11EdgeS003G003082X + frequencyEdge 3) = q11EdgeS003G003082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G003082F03LogArgument_exact : q11EdgeS003G003082F03U ^ 2 + q11EdgeS003G003082Y ^ 2 = q11EdgeS003G003082F03LogArgument := by
  have hBridge1 : q11EdgeS003G003082F03U = N3.frac (1855199001630985562469) (315320765905721405000) := rfl
  have hInt2 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1855199001630985562469 : Int) * (1855199001630985562469 : Int) * (99427185411370758423280913475174025000000 : Int) = (3441763335652605571673966566982320301375961 : Int) * 315320765905721405000 * 315320765905721405000 := rfl
  have hBridge6 : (q11EdgeS003G003082F03U * q11EdgeS003G003082F03U) = N3.frac (3441763335652605571673966566982320301375961) (99427185411370758423280913475174025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F03U ^ 2) = (q11EdgeS003G003082F03U * q11EdgeS003G003082F03U) := pow_two q11EdgeS003G003082F03U
  have hBridge8 : (q11EdgeS003G003082F03U ^ 2) = N3.frac (3441763335652605571673966566982320301375961) (99427185411370758423280913475174025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082Y = N3.frac (13597967902500000) (63064153181144281) := rfl
  have hInt10 : (63064153181144281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (63064153181144281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3977087416454830336931236539006961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13597967902500000 : Int) * (13597967902500000 : Int) * (3977087416454830336931236539006961 : Int) = (184904731077420249506250000000000 : Int) * 63064153181144281 * 63064153181144281 := rfl
  have hBridge14 : (q11EdgeS003G003082Y * q11EdgeS003G003082Y) = N3.frac (184904731077420249506250000000000) (3977087416454830336931236539006961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G003082Y ^ 2) = (q11EdgeS003G003082Y * q11EdgeS003G003082Y) := pow_two q11EdgeS003G003082Y
  have hBridge16 : (q11EdgeS003G003082Y ^ 2) = N3.frac (184904731077420249506250000000000) (3977087416454830336931236539006961) := hBridge15.trans hBridge14
  have hInt17 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3977087416454830336931236539006961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3441763335652605571673966566982320301375961 : Int) * 3977087416454830336931236539006961 + (184904731077420249506250000000000 : Int) * 99427185411370758423280913475174025000000) * (99427185411370758423280913475174025000000 : Int) = (3446385953929541077911622816982320301375961 : Int) * 99427185411370758423280913475174025000000 * 3977087416454830336931236539006961 := rfl
  have hBridge21 : ((q11EdgeS003G003082F03U ^ 2) + (q11EdgeS003G003082Y ^ 2)) = N3.frac (3446385953929541077911622816982320301375961) (99427185411370758423280913475174025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G003082F03LogArgument = N3.frac (3446385953929541077911622816982320301375961) (99427185411370758423280913475174025000000) := rfl
  have hInt23 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3446385953929541077911622816982320301375961 : Int) * 99427185411370758423280913475174025000000 = (3446385953929541077911622816982320301375961 : Int) * 99427185411370758423280913475174025000000 := rfl
  have hBridge26 : ((q11EdgeS003G003082F03U ^ 2) + (q11EdgeS003G003082Y ^ 2)) = q11EdgeS003G003082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G003082F03AtanArgument_exact : q11EdgeS003G003082F03U / q11EdgeS003G003082Y = q11EdgeS003G003082F03AtanArgument := by
  have hBridge1 : q11EdgeS003G003082F03U = N3.frac (1855199001630985562469) (315320765905721405000) := rfl
  have hBridge2 : q11EdgeS003G003082Y = N3.frac (13597967902500000) (63064153181144281) := rfl
  have hInt3 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (63064153181144281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22663279837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13597967902500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1855199001630985562469 : Int) * 63064153181144281 * (22663279837500000000 : Int) = (618399667210328520823 : Int) * 315320765905721405000 * (13597967902500000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G003082F03U / q11EdgeS003G003082Y) = N3.frac (618399667210328520823) (22663279837500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G003082F03AtanArgument = N3.frac (618399667210328520823) (22663279837500000000) := rfl
  have hInt10 : (22663279837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (22663279837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (618399667210328520823 : Int) * 22663279837500000000 = (618399667210328520823 : Int) * 22663279837500000000 := rfl
  have hBridge13 : (q11EdgeS003G003082F03U / q11EdgeS003G003082Y) = q11EdgeS003G003082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G003082F03LogK : Int := 5
def q11EdgeS003G003082F03LogDown : Rat := ((1190991369233 : Rat) / 1099511627776)
def q11EdgeS003G003082F03LogUp : Rat := ((595495684617 : Rat) / 549755813888)
def q11EdgeS003G003082F03LogY : Rat := ((91479741457 : Rat) / 2290502997009)
theorem q11EdgeS003G003082F03LogK_exact : logRed q11EdgeS003G003082F03LogArgument = q11EdgeS003G003082F03LogK := by
  have hBridge1 : q11EdgeS003G003082F03LogArgument = N3.frac (3446385953929541077911622816982320301375961) (99427185411370758423280913475174025000000) := rfl
  have hInt2 : (99427185411370758423280913475174025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-30251174450621035488700028335282860230359 : Int) * 3446385953929541077911622816982320301375961 + (1048578638579961288478629326188307865123325 : Int) * 99427185411370758423280913475174025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G003082F03LogArgument.num = (3446385953929541077911622816982320301375961 : Int) ∧ q11EdgeS003G003082F03LogArgument.den = (99427185411370758423280913475174025000000 : Nat) := N3.canonical hInt2 (-30251174450621035488700028335282860230359) (1048578638579961288478629326188307865123325) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 3446385953929541077911622816982320301375961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3446385953929541077911622816982320301375961 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3446385953929541077911622816982320301375961 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 99427185411370758423280913475174025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (99427185411370758423280913475174025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 99427185411370758423280913475174025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3181669933163864269544989231205568800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3446385953929541077911622816982320301375961 : Int) * 1 * (3181669933163864269544989231205568800000000 : Int) = (3446385953929541077911622816982320301375961 : Int) * 99427185411370758423280913475174025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G003082F03LogArgument / pow2z (5 : Int)) = N3.frac (3446385953929541077911622816982320301375961) (3181669933163864269544989231205568800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3181669933163864269544989231205568800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3181669933163864269544989231205568799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3446385953929541077911622816982320301375961 : Int) * 3 ≤ (4 : Int) * 3181669933163864269544989231205568800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2387521870866833844445088473875314295872117 rfl
  have hBridge42 : (q11EdgeS003G003082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3181669933163864269544989231205568800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3181669933163864269544989231205568799999999 rfl
  have hInt45 : (2 : Int) * 3181669933163864269544989231205568800000000 ≤ (3446385953929541077911622816982320301375961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3975817995460894694644889988535823304127883 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G003082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 136 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G003082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G003082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3446385953929541077911622816982320301375961 : Int) - (Nat.log2 99427185411370758423280913475174025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G003082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS003G003082F03LogDown_exact : rdn (q11EdgeS003G003082F03LogArgument / pow2z q11EdgeS003G003082F03LogK) = q11EdgeS003G003082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G003082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G003082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G003082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082F03LogArgument = N3.frac (3446385953929541077911622816982320301375961) (99427185411370758423280913475174025000000) := rfl
  have hInt10 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3181669933163864269544989231205568800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3446385953929541077911622816982320301375961 : Int) * 1 * (3181669933163864269544989231205568800000000 : Int) = (3446385953929541077911622816982320301375961 : Int) * 99427185411370758423280913475174025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082F03LogArgument / pow2z q11EdgeS003G003082F03LogK) = N3.frac (3446385953929541077911622816982320301375961) (3181669933163864269544989231205568800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3181669933163864269544989231205568800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1190991369233 : Int) * 3181669933163864269544989231205568800000000 ≤ (3446385953929541077911622816982320301375961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3113952044513935802213134372709041266292736 rfl
  have hInt18 : (3446385953929541077911622816982320301375961 : Int) * 1099511627776 < ((1190991369233 : Int)+1) * 3181669933163864269544989231205568800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67717888649928467331854858496527533707263 rfl
  have hBridge19 : (rdn (q11EdgeS003G003082F03LogArgument / pow2z q11EdgeS003G003082F03LogK)) = N3.frac (1190991369233) 1099511627776 := root129_rdn_cert (1190991369233 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G003082F03LogDown = N3.frac (1190991369233) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1190991369233 : Int) * 1099511627776 = (1190991369233 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G003082F03LogArgument / pow2z q11EdgeS003G003082F03LogK)) = q11EdgeS003G003082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G003082F03LogUp_exact : rup (q11EdgeS003G003082F03LogArgument / pow2z q11EdgeS003G003082F03LogK) = q11EdgeS003G003082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G003082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G003082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G003082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082F03LogArgument = N3.frac (3446385953929541077911622816982320301375961) (99427185411370758423280913475174025000000) := rfl
  have hInt10 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3181669933163864269544989231205568800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3446385953929541077911622816982320301375961 : Int) * 1 * (3181669933163864269544989231205568800000000 : Int) = (3446385953929541077911622816982320301375961 : Int) * 99427185411370758423280913475174025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082F03LogArgument / pow2z q11EdgeS003G003082F03LogK) = N3.frac (3446385953929541077911622816982320301375961) (3181669933163864269544989231205568800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3181669933163864269544989231205568800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1190991369234 : Int)-1) * 3181669933163864269544989231205568800000000 < (3446385953929541077911622816982320301375961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3113952044513935802213134372709041266292735 rfl
  have hInt18 : (3446385953929541077911622816982320301375961 : Int) * 1099511627776 ≤ (1190991369234 : Int) * 3181669933163864269544989231205568800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67717888649928467331854858496527533707264 rfl
  have hBridge19 : (rup (q11EdgeS003G003082F03LogArgument / pow2z q11EdgeS003G003082F03LogK)) = N3.frac (1190991369234) 1099511627776 := root129_rup_cert (1190991369234 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G003082F03LogUp = N3.frac (595495684617) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1190991369234 : Int) * 549755813888 = (595495684617 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G003082F03LogArgument / pow2z q11EdgeS003G003082F03LogK)) = q11EdgeS003G003082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G003082F03LogY_exact : logCoordinate q11EdgeS003G003082F03LogDown = q11EdgeS003G003082F03LogY := by
  have hBridge1 : q11EdgeS003G003082F03LogDown = N3.frac (1190991369233) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1190991369233 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (91479741457 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G003082F03LogDown - (1 : Rat)) = N3.frac (91479741457) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1190991369233 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2290502997009 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G003082F03LogDown + (1 : Rat)) = N3.frac (2290502997009) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2290502997009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2290502997009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (91479741457 : Int) * 1099511627776 * (2290502997009 : Int) = (91479741457 : Int) * 1099511627776 * (2290502997009 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G003082F03LogDown - (1 : Rat)) / (q11EdgeS003G003082F03LogDown + (1 : Rat))) = N3.frac (91479741457) (2290502997009) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G003082F03LogDown = ((q11EdgeS003G003082F03LogDown - (1 : Rat)) / (q11EdgeS003G003082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G003082F03LogDown = N3.frac (91479741457) (2290502997009) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G003082F03LogY = N3.frac (91479741457) (2290502997009) := rfl
  have hInt23 : (2290502997009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2290502997009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (91479741457 : Int) * 2290502997009 = (91479741457 : Int) * 2290502997009 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G003082F03LogDown = q11EdgeS003G003082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G003082F03LogH0 : Rat := ((1531089039030380073424254904149448713720043823066376350500746030870059213072956146522762631609969415148943438059878759594898572 : Rat) / 1530274612021495574188874250623792808456769487856888287687856139165581667786172895776375540791364552223137175824628630639044385)
def q11EdgeS003G003082F03LogH1 : Rat := ((97320047162403807125166643461128763738605441816122391747775886813665715483560436030819209867548420363 : Rat) / 291680666997277002187143029871557180747139757748708592180834405829221154668959372317589288401319427585)
def q11EdgeS003G003082F03LogH2 : Rat := ((11131945218090406773939848478705617441704121521659820822271283750996348840032 : Rat) / 55596303324661915583474153534775722735674115229038189057442750906453540034785)
def q11EdgeS003G003082F03LogH3 : Rat := ((303148421677147459933001935474266906806913673318135 : Rat) / 2119406112984971512791370533475997538564115720909197)
def q11EdgeS003G003082F03LogH4 : Rat := ((6420640073361408641416948 : Rat) / 57710443772379321692406891)
def q11EdgeS003G003082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G003082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G003082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G003082F03LogP1 : Rat := ((8368543097039564482849 : Rat) / 5246403979307211062946081)
def q11EdgeS003G003082F03LogP2 : Rat := ((70032513567008545568666313035009108815156801 : Rat) / 27524754714090539127160656278909058942391113258561)
def q11EdgeS003G003082F03LogP3 : Rat := ((586070107979519011140566682858954530201079979003428742964410206049 : Rat) / 144405982661459520996036762427988890222530169426073218331020132224554649441)
def q11EdgeS003G003082F03LogP4 : Rat := ((4904552956513235998796122668467032548803239809030260027616760783120915630767626216553601 : Rat) / 757612122070849356330241636030018651291272098048593745924245209946028973166128239785946203639790721)
def q11EdgeS003G003082F03LogP5 : Rat := ((41043962788293828408187172836080863388325932137494831355127284571271506216528542460782546543191574706653689249 : Rat) / 3974739252003884608282790261360500801186414254173735812176249712118393942301747781237339066990557278501655002141892547114401)
def q11EdgeS003G003082F03LogP6 : Rat := ((343478171467125073294829708913358692213029929783227359179005445020244848739754535139479413490615664177753178429504766247474636190401 : Rat) / 20853087828421747802893311489335278503381699173081938063780168434324586854137990554777566144088253712803555188660295204339185724771883009570401612481)
theorem q11EdgeS003G003082F03LogH6_exact : hsum (q11EdgeS003G003082F03LogY ^ 2) 6 0 = q11EdgeS003G003082F03LogH6 := by
  have hBridge1 : q11EdgeS003G003082F03LogY = N3.frac (91479741457) (2290502997009) := rfl
  have hInt2 : (2290502997009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2290502997009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5246403979307211062946081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (91479741457 : Int) * (91479741457 : Int) * (5246403979307211062946081 : Int) = (8368543097039564482849 : Int) * 2290502997009 * 2290502997009 := rfl
  have hBridge6 : (q11EdgeS003G003082F03LogY * q11EdgeS003G003082F03LogY) = N3.frac (8368543097039564482849) (5246403979307211062946081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F03LogY ^ 2) = (q11EdgeS003G003082F03LogY * q11EdgeS003G003082F03LogY) := pow_two q11EdgeS003G003082F03LogY
  have hBridge8 : (q11EdgeS003G003082F03LogY ^ 2) = N3.frac (8368543097039564482849) (5246403979307211062946081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G003082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G003082F03LogH5_exact : hsum (q11EdgeS003G003082F03LogY ^ 2) 5 1 = q11EdgeS003G003082F03LogH5 := by
  have hBridge1 : q11EdgeS003G003082F03LogY = N3.frac (91479741457) (2290502997009) := rfl
  have hInt2 : (2290502997009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2290502997009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5246403979307211062946081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (91479741457 : Int) * (91479741457 : Int) * (5246403979307211062946081 : Int) = (8368543097039564482849 : Int) * 2290502997009 * 2290502997009 := rfl
  have hBridge6 : (q11EdgeS003G003082F03LogY * q11EdgeS003G003082F03LogY) = N3.frac (8368543097039564482849) (5246403979307211062946081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F03LogY ^ 2) = (q11EdgeS003G003082F03LogY * q11EdgeS003G003082F03LogY) := pow_two q11EdgeS003G003082F03LogY
  have hBridge8 : (q11EdgeS003G003082F03LogY ^ 2) = N3.frac (8368543097039564482849) (5246403979307211062946081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5246403979307211062946081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8368543097039564482849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5246403979307211062946081 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G003082F03LogY ^ 2) * q11EdgeS003G003082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G003082F03LogY ^ 2) * q11EdgeS003G003082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G003082F03LogY ^ 2) * q11EdgeS003G003082F03LogH6)) = q11EdgeS003G003082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082F03LogY ^ 2) 5 0 q11EdgeS003G003082F03LogH6 q11EdgeS003G003082F03LogH5 q11EdgeS003G003082F03LogH6_exact hBridge32
theorem q11EdgeS003G003082F03LogH4_exact : hsum (q11EdgeS003G003082F03LogY ^ 2) 4 2 = q11EdgeS003G003082F03LogH4 := by
  have hBridge1 : q11EdgeS003G003082F03LogY = N3.frac (91479741457) (2290502997009) := rfl
  have hInt2 : (2290502997009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2290502997009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5246403979307211062946081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (91479741457 : Int) * (91479741457 : Int) * (5246403979307211062946081 : Int) = (8368543097039564482849 : Int) * 2290502997009 * 2290502997009 := rfl
  have hBridge6 : (q11EdgeS003G003082F03LogY * q11EdgeS003G003082F03LogY) = N3.frac (8368543097039564482849) (5246403979307211062946081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F03LogY ^ 2) = (q11EdgeS003G003082F03LogY * q11EdgeS003G003082F03LogY) := pow_two q11EdgeS003G003082F03LogY
  have hBridge8 : (q11EdgeS003G003082F03LogY ^ 2) = N3.frac (8368543097039564482849) (5246403979307211062946081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082F03LogH4 = N3.frac (6420640073361408641416948) (57710443772379321692406891) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5246403979307211062946081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57710443772379321692406891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8368543097039564482849 : Int) * (1 : Int) * (57710443772379321692406891 : Int) = (8368543097039564482849 : Int) * 5246403979307211062946081 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G003082F03LogY ^ 2) * q11EdgeS003G003082F03LogH5) = N3.frac (8368543097039564482849) (57710443772379321692406891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57710443772379321692406891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (57710443772379321692406891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57710443772379321692406891 + (8368543097039564482849 : Int) * 9) * (57710443772379321692406891 : Int) = (6420640073361408641416948 : Int) * 9 * 57710443772379321692406891 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G003082F03LogY ^ 2) * q11EdgeS003G003082F03LogH5)) = N3.frac (6420640073361408641416948) (57710443772379321692406891) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (57710443772379321692406891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (57710443772379321692406891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6420640073361408641416948 : Int) * 57710443772379321692406891 = (6420640073361408641416948 : Int) * 57710443772379321692406891 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G003082F03LogY ^ 2) * q11EdgeS003G003082F03LogH5)) = q11EdgeS003G003082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082F03LogY ^ 2) 4 1 q11EdgeS003G003082F03LogH5 q11EdgeS003G003082F03LogH4 q11EdgeS003G003082F03LogH5_exact hBridge32
theorem q11EdgeS003G003082F03LogH3_exact : hsum (q11EdgeS003G003082F03LogY ^ 2) 3 3 = q11EdgeS003G003082F03LogH3 := by
  have hBridge1 : q11EdgeS003G003082F03LogY = N3.frac (91479741457) (2290502997009) := rfl
  have hInt2 : (2290502997009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2290502997009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5246403979307211062946081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (91479741457 : Int) * (91479741457 : Int) * (5246403979307211062946081 : Int) = (8368543097039564482849 : Int) * 2290502997009 * 2290502997009 := rfl
  have hBridge6 : (q11EdgeS003G003082F03LogY * q11EdgeS003G003082F03LogY) = N3.frac (8368543097039564482849) (5246403979307211062946081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F03LogY ^ 2) = (q11EdgeS003G003082F03LogY * q11EdgeS003G003082F03LogY) := pow_two q11EdgeS003G003082F03LogY
  have hBridge8 : (q11EdgeS003G003082F03LogY ^ 2) = N3.frac (8368543097039564482849) (5246403979307211062946081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082F03LogH3 = N3.frac (303148421677147459933001935474266906806913673318135) (2119406112984971512791370533475997538564115720909197) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082F03LogH4 = N3.frac (6420640073361408641416948) (57710443772379321692406891) := rfl
  have hInt19 : (5246403979307211062946081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (57710443772379321692406891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (302772301854995930398767219067999648366302245844171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8368543097039564482849 : Int) * (6420640073361408641416948 : Int) * (302772301854995930398767219067999648366302245844171 : Int) = (53731403164504219176388058038179777230203924852 : Int) * 5246403979307211062946081 * 57710443772379321692406891 := rfl
  have hBridge23 : ((q11EdgeS003G003082F03LogY ^ 2) * q11EdgeS003G003082F03LogH4) = N3.frac (53731403164504219176388058038179777230203924852) (302772301854995930398767219067999648366302245844171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (302772301854995930398767219067999648366302245844171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2119406112984971512791370533475997538564115720909197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 302772301854995930398767219067999648366302245844171 + (53731403164504219176388058038179777230203924852 : Int) * 7) * (2119406112984971512791370533475997538564115720909197 : Int) = (303148421677147459933001935474266906806913673318135 : Int) * 7 * 302772301854995930398767219067999648366302245844171 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G003082F03LogY ^ 2) * q11EdgeS003G003082F03LogH4)) = N3.frac (303148421677147459933001935474266906806913673318135) (2119406112984971512791370533475997538564115720909197) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2119406112984971512791370533475997538564115720909197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2119406112984971512791370533475997538564115720909197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (303148421677147459933001935474266906806913673318135 : Int) * 2119406112984971512791370533475997538564115720909197 = (303148421677147459933001935474266906806913673318135 : Int) * 2119406112984971512791370533475997538564115720909197 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G003082F03LogY ^ 2) * q11EdgeS003G003082F03LogH4)) = q11EdgeS003G003082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082F03LogY ^ 2) 3 2 q11EdgeS003G003082F03LogH4 q11EdgeS003G003082F03LogH3 q11EdgeS003G003082F03LogH4_exact hBridge32
theorem q11EdgeS003G003082F03LogH2_exact : hsum (q11EdgeS003G003082F03LogY ^ 2) 2 4 = q11EdgeS003G003082F03LogH2 := by
  have hBridge1 : q11EdgeS003G003082F03LogY = N3.frac (91479741457) (2290502997009) := rfl
  have hInt2 : (2290502997009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2290502997009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5246403979307211062946081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (91479741457 : Int) * (91479741457 : Int) * (5246403979307211062946081 : Int) = (8368543097039564482849 : Int) * 2290502997009 * 2290502997009 := rfl
  have hBridge6 : (q11EdgeS003G003082F03LogY * q11EdgeS003G003082F03LogY) = N3.frac (8368543097039564482849) (5246403979307211062946081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F03LogY ^ 2) = (q11EdgeS003G003082F03LogY * q11EdgeS003G003082F03LogY) := pow_two q11EdgeS003G003082F03LogY
  have hBridge8 : (q11EdgeS003G003082F03LogY ^ 2) = N3.frac (8368543097039564482849) (5246403979307211062946081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082F03LogH2 = N3.frac (11131945218090406773939848478705617441704121521659820822271283750996348840032) (55596303324661915583474153534775722735674115229038189057442750906453540034785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082F03LogH3 = N3.frac (303148421677147459933001935474266906806913673318135) (2119406112984971512791370533475997538564115720909197) := rfl
  have hInt19 : (5246403979307211062946081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2119406112984971512791370533475997538564115720909197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11119260664932383116694830706955144547134823045807637811488550181290708006957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8368543097039564482849 : Int) * (303148421677147459933001935474266906806913673318135 : Int) * (11119260664932383116694830706955144547134823045807637811488550181290708006957 : Int) = (2536910631604731449003554350094578913859695170436602156546713941128166615 : Int) * 5246403979307211062946081 * 2119406112984971512791370533475997538564115720909197 := rfl
  have hBridge23 : ((q11EdgeS003G003082F03LogY ^ 2) * q11EdgeS003G003082F03LogH3) = N3.frac (2536910631604731449003554350094578913859695170436602156546713941128166615) (11119260664932383116694830706955144547134823045807637811488550181290708006957) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11119260664932383116694830706955144547134823045807637811488550181290708006957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (55596303324661915583474153534775722735674115229038189057442750906453540034785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11119260664932383116694830706955144547134823045807637811488550181290708006957 + (2536910631604731449003554350094578913859695170436602156546713941128166615 : Int) * 5) * (55596303324661915583474153534775722735674115229038189057442750906453540034785 : Int) = (11131945218090406773939848478705617441704121521659820822271283750996348840032 : Int) * 5 * 11119260664932383116694830706955144547134823045807637811488550181290708006957 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G003082F03LogY ^ 2) * q11EdgeS003G003082F03LogH3)) = N3.frac (11131945218090406773939848478705617441704121521659820822271283750996348840032) (55596303324661915583474153534775722735674115229038189057442750906453540034785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (55596303324661915583474153534775722735674115229038189057442750906453540034785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (55596303324661915583474153534775722735674115229038189057442750906453540034785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11131945218090406773939848478705617441704121521659820822271283750996348840032 : Int) * 55596303324661915583474153534775722735674115229038189057442750906453540034785 = (11131945218090406773939848478705617441704121521659820822271283750996348840032 : Int) * 55596303324661915583474153534775722735674115229038189057442750906453540034785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G003082F03LogY ^ 2) * q11EdgeS003G003082F03LogH3)) = q11EdgeS003G003082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082F03LogY ^ 2) 2 3 q11EdgeS003G003082F03LogH3 q11EdgeS003G003082F03LogH2 q11EdgeS003G003082F03LogH3_exact hBridge32
theorem q11EdgeS003G003082F03LogH1_exact : hsum (q11EdgeS003G003082F03LogY ^ 2) 1 5 = q11EdgeS003G003082F03LogH1 := by
  have hBridge1 : q11EdgeS003G003082F03LogY = N3.frac (91479741457) (2290502997009) := rfl
  have hInt2 : (2290502997009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2290502997009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5246403979307211062946081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (91479741457 : Int) * (91479741457 : Int) * (5246403979307211062946081 : Int) = (8368543097039564482849 : Int) * 2290502997009 * 2290502997009 := rfl
  have hBridge6 : (q11EdgeS003G003082F03LogY * q11EdgeS003G003082F03LogY) = N3.frac (8368543097039564482849) (5246403979307211062946081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F03LogY ^ 2) = (q11EdgeS003G003082F03LogY * q11EdgeS003G003082F03LogY) := pow_two q11EdgeS003G003082F03LogY
  have hBridge8 : (q11EdgeS003G003082F03LogY ^ 2) = N3.frac (8368543097039564482849) (5246403979307211062946081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082F03LogH1 = N3.frac (97320047162403807125166643461128763738605441816122391747775886813665715483560436030819209867548420363) (291680666997277002187143029871557180747139757748708592180834405829221154668959372317589288401319427585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082F03LogH2 = N3.frac (11131945218090406773939848478705617441704121521659820822271283750996348840032) (55596303324661915583474153534775722735674115229038189057442750906453540034785) := rfl
  have hInt19 : (5246403979307211062946081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (55596303324661915583474153534775722735674115229038189057442750906453540034785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (291680666997277002187143029871557180747139757748708592180834405829221154668959372317589288401319427585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8368543097039564482849 : Int) * (11131945218090406773939848478705617441704121521659820822271283750996348840032 : Int) * (291680666997277002187143029871557180747139757748708592180834405829221154668959372317589288401319427585 : Int) = (93158163311473062785633503943036822892189233219527687497751537258663927240645258289447067108611168 : Int) * 5246403979307211062946081 * 55596303324661915583474153534775722735674115229038189057442750906453540034785 := rfl
  have hBridge23 : ((q11EdgeS003G003082F03LogY ^ 2) * q11EdgeS003G003082F03LogH2) = N3.frac (93158163311473062785633503943036822892189233219527687497751537258663927240645258289447067108611168) (291680666997277002187143029871557180747139757748708592180834405829221154668959372317589288401319427585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (291680666997277002187143029871557180747139757748708592180834405829221154668959372317589288401319427585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (291680666997277002187143029871557180747139757748708592180834405829221154668959372317589288401319427585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 291680666997277002187143029871557180747139757748708592180834405829221154668959372317589288401319427585 + (93158163311473062785633503943036822892189233219527687497751537258663927240645258289447067108611168 : Int) * 3) * (291680666997277002187143029871557180747139757748708592180834405829221154668959372317589288401319427585 : Int) = (97320047162403807125166643461128763738605441816122391747775886813665715483560436030819209867548420363 : Int) * 3 * 291680666997277002187143029871557180747139757748708592180834405829221154668959372317589288401319427585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G003082F03LogY ^ 2) * q11EdgeS003G003082F03LogH2)) = N3.frac (97320047162403807125166643461128763738605441816122391747775886813665715483560436030819209867548420363) (291680666997277002187143029871557180747139757748708592180834405829221154668959372317589288401319427585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (291680666997277002187143029871557180747139757748708592180834405829221154668959372317589288401319427585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (291680666997277002187143029871557180747139757748708592180834405829221154668959372317589288401319427585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (97320047162403807125166643461128763738605441816122391747775886813665715483560436030819209867548420363 : Int) * 291680666997277002187143029871557180747139757748708592180834405829221154668959372317589288401319427585 = (97320047162403807125166643461128763738605441816122391747775886813665715483560436030819209867548420363 : Int) * 291680666997277002187143029871557180747139757748708592180834405829221154668959372317589288401319427585 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G003082F03LogY ^ 2) * q11EdgeS003G003082F03LogH2)) = q11EdgeS003G003082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082F03LogY ^ 2) 1 4 q11EdgeS003G003082F03LogH2 q11EdgeS003G003082F03LogH1 q11EdgeS003G003082F03LogH2_exact hBridge32
theorem q11EdgeS003G003082F03LogH0_exact : hsum (q11EdgeS003G003082F03LogY ^ 2) 0 6 = q11EdgeS003G003082F03LogH0 := by
  have hBridge1 : q11EdgeS003G003082F03LogY = N3.frac (91479741457) (2290502997009) := rfl
  have hInt2 : (2290502997009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2290502997009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5246403979307211062946081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (91479741457 : Int) * (91479741457 : Int) * (5246403979307211062946081 : Int) = (8368543097039564482849 : Int) * 2290502997009 * 2290502997009 := rfl
  have hBridge6 : (q11EdgeS003G003082F03LogY * q11EdgeS003G003082F03LogY) = N3.frac (8368543097039564482849) (5246403979307211062946081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F03LogY ^ 2) = (q11EdgeS003G003082F03LogY * q11EdgeS003G003082F03LogY) := pow_two q11EdgeS003G003082F03LogY
  have hBridge8 : (q11EdgeS003G003082F03LogY ^ 2) = N3.frac (8368543097039564482849) (5246403979307211062946081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082F03LogH0 = N3.frac (1531089039030380073424254904149448713720043823066376350500746030870059213072956146522762631609969415148943438059878759594898572) (1530274612021495574188874250623792808456769487856888287687856139165581667786172895776375540791364552223137175824628630639044385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082F03LogH1 = N3.frac (97320047162403807125166643461128763738605441816122391747775886813665715483560436030819209867548420363) (291680666997277002187143029871557180747139757748708592180834405829221154668959372317589288401319427585) := rfl
  have hInt19 : (5246403979307211062946081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (291680666997277002187143029871557180747139757748708592180834405829221154668959372317589288401319427585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1530274612021495574188874250623792808456769487856888287687856139165581667786172895776375540791364552223137175824628630639044385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8368543097039564482849 : Int) * (97320047162403807125166643461128763738605441816122391747775886813665715483560436030819209867548420363 : Int) * (1530274612021495574188874250623792808456769487856888287687856139165581667786172895776375540791364552223137175824628630639044385 : Int) = (814427008884499235380653525655905263274335209488062812889891704477545286783250746387090818604862925806262235250128955854187 : Int) * 5246403979307211062946081 * 291680666997277002187143029871557180747139757748708592180834405829221154668959372317589288401319427585 := rfl
  have hBridge23 : ((q11EdgeS003G003082F03LogY ^ 2) * q11EdgeS003G003082F03LogH1) = N3.frac (814427008884499235380653525655905263274335209488062812889891704477545286783250746387090818604862925806262235250128955854187) (1530274612021495574188874250623792808456769487856888287687856139165581667786172895776375540791364552223137175824628630639044385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1530274612021495574188874250623792808456769487856888287687856139165581667786172895776375540791364552223137175824628630639044385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1530274612021495574188874250623792808456769487856888287687856139165581667786172895776375540791364552223137175824628630639044385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1530274612021495574188874250623792808456769487856888287687856139165581667786172895776375540791364552223137175824628630639044385 + (814427008884499235380653525655905263274335209488062812889891704477545286783250746387090818604862925806262235250128955854187 : Int) * 1) * (1530274612021495574188874250623792808456769487856888287687856139165581667786172895776375540791364552223137175824628630639044385 : Int) = (1531089039030380073424254904149448713720043823066376350500746030870059213072956146522762631609969415148943438059878759594898572 : Int) * 1 * 1530274612021495574188874250623792808456769487856888287687856139165581667786172895776375540791364552223137175824628630639044385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G003082F03LogY ^ 2) * q11EdgeS003G003082F03LogH1)) = N3.frac (1531089039030380073424254904149448713720043823066376350500746030870059213072956146522762631609969415148943438059878759594898572) (1530274612021495574188874250623792808456769487856888287687856139165581667786172895776375540791364552223137175824628630639044385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1530274612021495574188874250623792808456769487856888287687856139165581667786172895776375540791364552223137175824628630639044385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1530274612021495574188874250623792808456769487856888287687856139165581667786172895776375540791364552223137175824628630639044385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1531089039030380073424254904149448713720043823066376350500746030870059213072956146522762631609969415148943438059878759594898572 : Int) * 1530274612021495574188874250623792808456769487856888287687856139165581667786172895776375540791364552223137175824628630639044385 = (1531089039030380073424254904149448713720043823066376350500746030870059213072956146522762631609969415148943438059878759594898572 : Int) * 1530274612021495574188874250623792808456769487856888287687856139165581667786172895776375540791364552223137175824628630639044385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G003082F03LogY ^ 2) * q11EdgeS003G003082F03LogH1)) = q11EdgeS003G003082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082F03LogY ^ 2) 0 5 q11EdgeS003G003082F03LogH1 q11EdgeS003G003082F03LogH0 q11EdgeS003G003082F03LogH1_exact hBridge32
theorem q11EdgeS003G003082F03LogP0_exact : (q11EdgeS003G003082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G003082F03LogP0 := by
  have hBridge1 : q11EdgeS003G003082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G003082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G003082F03LogP1_exact : (q11EdgeS003G003082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G003082F03LogP1 := by
  have hBridge1 : q11EdgeS003G003082F03LogP1 = N3.frac (8368543097039564482849) (5246403979307211062946081) := rfl
  have hBridge2 : q11EdgeS003G003082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G003082F03LogY = N3.frac (91479741457) (2290502997009) := rfl
  have hInt4 : (2290502997009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2290502997009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5246403979307211062946081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (91479741457 : Int) * (91479741457 : Int) * (5246403979307211062946081 : Int) = (8368543097039564482849 : Int) * 2290502997009 * 2290502997009 := rfl
  have hBridge8 : (q11EdgeS003G003082F03LogY * q11EdgeS003G003082F03LogY) = N3.frac (8368543097039564482849) (5246403979307211062946081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082F03LogY ^ 2) = (q11EdgeS003G003082F03LogY * q11EdgeS003G003082F03LogY) := pow_two q11EdgeS003G003082F03LogY
  have hBridge10 : (q11EdgeS003G003082F03LogY ^ 2) = N3.frac (8368543097039564482849) (5246403979307211062946081) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5246403979307211062946081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5246403979307211062946081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8368543097039564482849 : Int) * (5246403979307211062946081 : Int) = (8368543097039564482849 : Int) * 1 * 5246403979307211062946081 := rfl
  have hBridge15 : (q11EdgeS003G003082F03LogP0 * (q11EdgeS003G003082F03LogY ^ 2)) = N3.frac (8368543097039564482849) (5246403979307211062946081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5246403979307211062946081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5246403979307211062946081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8368543097039564482849 : Int) * 5246403979307211062946081 = (8368543097039564482849 : Int) * 5246403979307211062946081 := rfl
  have hBridge19 : (q11EdgeS003G003082F03LogP0 * (q11EdgeS003G003082F03LogY ^ 2)) = q11EdgeS003G003082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082F03LogY ^ 2) 0 q11EdgeS003G003082F03LogP0 q11EdgeS003G003082F03LogP1 q11EdgeS003G003082F03LogP0_exact hBridge19
theorem q11EdgeS003G003082F03LogP2_exact : (q11EdgeS003G003082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G003082F03LogP2 := by
  have hBridge1 : q11EdgeS003G003082F03LogP2 = N3.frac (70032513567008545568666313035009108815156801) (27524754714090539127160656278909058942391113258561) := rfl
  have hBridge2 : q11EdgeS003G003082F03LogP1 = N3.frac (8368543097039564482849) (5246403979307211062946081) := rfl
  have hBridge3 : q11EdgeS003G003082F03LogY = N3.frac (91479741457) (2290502997009) := rfl
  have hInt4 : (2290502997009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2290502997009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5246403979307211062946081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (91479741457 : Int) * (91479741457 : Int) * (5246403979307211062946081 : Int) = (8368543097039564482849 : Int) * 2290502997009 * 2290502997009 := rfl
  have hBridge8 : (q11EdgeS003G003082F03LogY * q11EdgeS003G003082F03LogY) = N3.frac (8368543097039564482849) (5246403979307211062946081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082F03LogY ^ 2) = (q11EdgeS003G003082F03LogY * q11EdgeS003G003082F03LogY) := pow_two q11EdgeS003G003082F03LogY
  have hBridge10 : (q11EdgeS003G003082F03LogY ^ 2) = N3.frac (8368543097039564482849) (5246403979307211062946081) := hBridge9.trans hBridge8
  have hInt11 : (5246403979307211062946081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5246403979307211062946081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27524754714090539127160656278909058942391113258561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8368543097039564482849 : Int) * (8368543097039564482849 : Int) * (27524754714090539127160656278909058942391113258561 : Int) = (70032513567008545568666313035009108815156801 : Int) * 5246403979307211062946081 * 5246403979307211062946081 := rfl
  have hBridge15 : (q11EdgeS003G003082F03LogP1 * (q11EdgeS003G003082F03LogY ^ 2)) = N3.frac (70032513567008545568666313035009108815156801) (27524754714090539127160656278909058942391113258561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27524754714090539127160656278909058942391113258561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27524754714090539127160656278909058942391113258561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (70032513567008545568666313035009108815156801 : Int) * 27524754714090539127160656278909058942391113258561 = (70032513567008545568666313035009108815156801 : Int) * 27524754714090539127160656278909058942391113258561 := rfl
  have hBridge19 : (q11EdgeS003G003082F03LogP1 * (q11EdgeS003G003082F03LogY ^ 2)) = q11EdgeS003G003082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082F03LogY ^ 2) 1 q11EdgeS003G003082F03LogP1 q11EdgeS003G003082F03LogP2 q11EdgeS003G003082F03LogP1_exact hBridge19
theorem q11EdgeS003G003082F03LogP3_exact : (q11EdgeS003G003082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G003082F03LogP3 := by
  have hBridge1 : q11EdgeS003G003082F03LogP3 = N3.frac (586070107979519011140566682858954530201079979003428742964410206049) (144405982661459520996036762427988890222530169426073218331020132224554649441) := rfl
  have hBridge2 : q11EdgeS003G003082F03LogP2 = N3.frac (70032513567008545568666313035009108815156801) (27524754714090539127160656278909058942391113258561) := rfl
  have hBridge3 : q11EdgeS003G003082F03LogY = N3.frac (91479741457) (2290502997009) := rfl
  have hInt4 : (2290502997009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2290502997009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5246403979307211062946081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (91479741457 : Int) * (91479741457 : Int) * (5246403979307211062946081 : Int) = (8368543097039564482849 : Int) * 2290502997009 * 2290502997009 := rfl
  have hBridge8 : (q11EdgeS003G003082F03LogY * q11EdgeS003G003082F03LogY) = N3.frac (8368543097039564482849) (5246403979307211062946081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082F03LogY ^ 2) = (q11EdgeS003G003082F03LogY * q11EdgeS003G003082F03LogY) := pow_two q11EdgeS003G003082F03LogY
  have hBridge10 : (q11EdgeS003G003082F03LogY ^ 2) = N3.frac (8368543097039564482849) (5246403979307211062946081) := hBridge9.trans hBridge8
  have hInt11 : (27524754714090539127160656278909058942391113258561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5246403979307211062946081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (144405982661459520996036762427988890222530169426073218331020132224554649441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (70032513567008545568666313035009108815156801 : Int) * (8368543097039564482849 : Int) * (144405982661459520996036762427988890222530169426073218331020132224554649441 : Int) = (586070107979519011140566682858954530201079979003428742964410206049 : Int) * 27524754714090539127160656278909058942391113258561 * 5246403979307211062946081 := rfl
  have hBridge15 : (q11EdgeS003G003082F03LogP2 * (q11EdgeS003G003082F03LogY ^ 2)) = N3.frac (586070107979519011140566682858954530201079979003428742964410206049) (144405982661459520996036762427988890222530169426073218331020132224554649441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (144405982661459520996036762427988890222530169426073218331020132224554649441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (144405982661459520996036762427988890222530169426073218331020132224554649441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (586070107979519011140566682858954530201079979003428742964410206049 : Int) * 144405982661459520996036762427988890222530169426073218331020132224554649441 = (586070107979519011140566682858954530201079979003428742964410206049 : Int) * 144405982661459520996036762427988890222530169426073218331020132224554649441 := rfl
  have hBridge19 : (q11EdgeS003G003082F03LogP2 * (q11EdgeS003G003082F03LogY ^ 2)) = q11EdgeS003G003082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082F03LogY ^ 2) 2 q11EdgeS003G003082F03LogP2 q11EdgeS003G003082F03LogP3 q11EdgeS003G003082F03LogP2_exact hBridge19
theorem q11EdgeS003G003082F03LogP4_exact : (q11EdgeS003G003082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G003082F03LogP4 := by
  have hBridge1 : q11EdgeS003G003082F03LogP4 = N3.frac (4904552956513235998796122668467032548803239809030260027616760783120915630767626216553601) (757612122070849356330241636030018651291272098048593745924245209946028973166128239785946203639790721) := rfl
  have hBridge2 : q11EdgeS003G003082F03LogP3 = N3.frac (586070107979519011140566682858954530201079979003428742964410206049) (144405982661459520996036762427988890222530169426073218331020132224554649441) := rfl
  have hBridge3 : q11EdgeS003G003082F03LogY = N3.frac (91479741457) (2290502997009) := rfl
  have hInt4 : (2290502997009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2290502997009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5246403979307211062946081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (91479741457 : Int) * (91479741457 : Int) * (5246403979307211062946081 : Int) = (8368543097039564482849 : Int) * 2290502997009 * 2290502997009 := rfl
  have hBridge8 : (q11EdgeS003G003082F03LogY * q11EdgeS003G003082F03LogY) = N3.frac (8368543097039564482849) (5246403979307211062946081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082F03LogY ^ 2) = (q11EdgeS003G003082F03LogY * q11EdgeS003G003082F03LogY) := pow_two q11EdgeS003G003082F03LogY
  have hBridge10 : (q11EdgeS003G003082F03LogY ^ 2) = N3.frac (8368543097039564482849) (5246403979307211062946081) := hBridge9.trans hBridge8
  have hInt11 : (144405982661459520996036762427988890222530169426073218331020132224554649441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5246403979307211062946081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (757612122070849356330241636030018651291272098048593745924245209946028973166128239785946203639790721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (586070107979519011140566682858954530201079979003428742964410206049 : Int) * (8368543097039564482849 : Int) * (757612122070849356330241636030018651291272098048593745924245209946028973166128239785946203639790721 : Int) = (4904552956513235998796122668467032548803239809030260027616760783120915630767626216553601 : Int) * 144405982661459520996036762427988890222530169426073218331020132224554649441 * 5246403979307211062946081 := rfl
  have hBridge15 : (q11EdgeS003G003082F03LogP3 * (q11EdgeS003G003082F03LogY ^ 2)) = N3.frac (4904552956513235998796122668467032548803239809030260027616760783120915630767626216553601) (757612122070849356330241636030018651291272098048593745924245209946028973166128239785946203639790721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (757612122070849356330241636030018651291272098048593745924245209946028973166128239785946203639790721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (757612122070849356330241636030018651291272098048593745924245209946028973166128239785946203639790721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4904552956513235998796122668467032548803239809030260027616760783120915630767626216553601 : Int) * 757612122070849356330241636030018651291272098048593745924245209946028973166128239785946203639790721 = (4904552956513235998796122668467032548803239809030260027616760783120915630767626216553601 : Int) * 757612122070849356330241636030018651291272098048593745924245209946028973166128239785946203639790721 := rfl
  have hBridge19 : (q11EdgeS003G003082F03LogP3 * (q11EdgeS003G003082F03LogY ^ 2)) = q11EdgeS003G003082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082F03LogY ^ 2) 3 q11EdgeS003G003082F03LogP3 q11EdgeS003G003082F03LogP4 q11EdgeS003G003082F03LogP3_exact hBridge19
theorem q11EdgeS003G003082F03LogP5_exact : (q11EdgeS003G003082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G003082F03LogP5 := by
  have hBridge1 : q11EdgeS003G003082F03LogP5 = N3.frac (41043962788293828408187172836080863388325932137494831355127284571271506216528542460782546543191574706653689249) (3974739252003884608282790261360500801186414254173735812176249712118393942301747781237339066990557278501655002141892547114401) := rfl
  have hBridge2 : q11EdgeS003G003082F03LogP4 = N3.frac (4904552956513235998796122668467032548803239809030260027616760783120915630767626216553601) (757612122070849356330241636030018651291272098048593745924245209946028973166128239785946203639790721) := rfl
  have hBridge3 : q11EdgeS003G003082F03LogY = N3.frac (91479741457) (2290502997009) := rfl
  have hInt4 : (2290502997009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2290502997009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5246403979307211062946081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (91479741457 : Int) * (91479741457 : Int) * (5246403979307211062946081 : Int) = (8368543097039564482849 : Int) * 2290502997009 * 2290502997009 := rfl
  have hBridge8 : (q11EdgeS003G003082F03LogY * q11EdgeS003G003082F03LogY) = N3.frac (8368543097039564482849) (5246403979307211062946081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082F03LogY ^ 2) = (q11EdgeS003G003082F03LogY * q11EdgeS003G003082F03LogY) := pow_two q11EdgeS003G003082F03LogY
  have hBridge10 : (q11EdgeS003G003082F03LogY ^ 2) = N3.frac (8368543097039564482849) (5246403979307211062946081) := hBridge9.trans hBridge8
  have hInt11 : (757612122070849356330241636030018651291272098048593745924245209946028973166128239785946203639790721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5246403979307211062946081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3974739252003884608282790261360500801186414254173735812176249712118393942301747781237339066990557278501655002141892547114401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4904552956513235998796122668467032548803239809030260027616760783120915630767626216553601 : Int) * (8368543097039564482849 : Int) * (3974739252003884608282790261360500801186414254173735812176249712118393942301747781237339066990557278501655002141892547114401 : Int) = (41043962788293828408187172836080863388325932137494831355127284571271506216528542460782546543191574706653689249 : Int) * 757612122070849356330241636030018651291272098048593745924245209946028973166128239785946203639790721 * 5246403979307211062946081 := rfl
  have hBridge15 : (q11EdgeS003G003082F03LogP4 * (q11EdgeS003G003082F03LogY ^ 2)) = N3.frac (41043962788293828408187172836080863388325932137494831355127284571271506216528542460782546543191574706653689249) (3974739252003884608282790261360500801186414254173735812176249712118393942301747781237339066990557278501655002141892547114401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3974739252003884608282790261360500801186414254173735812176249712118393942301747781237339066990557278501655002141892547114401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3974739252003884608282790261360500801186414254173735812176249712118393942301747781237339066990557278501655002141892547114401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41043962788293828408187172836080863388325932137494831355127284571271506216528542460782546543191574706653689249 : Int) * 3974739252003884608282790261360500801186414254173735812176249712118393942301747781237339066990557278501655002141892547114401 = (41043962788293828408187172836080863388325932137494831355127284571271506216528542460782546543191574706653689249 : Int) * 3974739252003884608282790261360500801186414254173735812176249712118393942301747781237339066990557278501655002141892547114401 := rfl
  have hBridge19 : (q11EdgeS003G003082F03LogP4 * (q11EdgeS003G003082F03LogY ^ 2)) = q11EdgeS003G003082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082F03LogY ^ 2) 4 q11EdgeS003G003082F03LogP4 q11EdgeS003G003082F03LogP5 q11EdgeS003G003082F03LogP4_exact hBridge19
theorem q11EdgeS003G003082F03LogP6_exact : (q11EdgeS003G003082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G003082F03LogP6 := by
  have hBridge1 : q11EdgeS003G003082F03LogP6 = N3.frac (343478171467125073294829708913358692213029929783227359179005445020244848739754535139479413490615664177753178429504766247474636190401) (20853087828421747802893311489335278503381699173081938063780168434324586854137990554777566144088253712803555188660295204339185724771883009570401612481) := rfl
  have hBridge2 : q11EdgeS003G003082F03LogP5 = N3.frac (41043962788293828408187172836080863388325932137494831355127284571271506216528542460782546543191574706653689249) (3974739252003884608282790261360500801186414254173735812176249712118393942301747781237339066990557278501655002141892547114401) := rfl
  have hBridge3 : q11EdgeS003G003082F03LogY = N3.frac (91479741457) (2290502997009) := rfl
  have hInt4 : (2290502997009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2290502997009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5246403979307211062946081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (91479741457 : Int) * (91479741457 : Int) * (5246403979307211062946081 : Int) = (8368543097039564482849 : Int) * 2290502997009 * 2290502997009 := rfl
  have hBridge8 : (q11EdgeS003G003082F03LogY * q11EdgeS003G003082F03LogY) = N3.frac (8368543097039564482849) (5246403979307211062946081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082F03LogY ^ 2) = (q11EdgeS003G003082F03LogY * q11EdgeS003G003082F03LogY) := pow_two q11EdgeS003G003082F03LogY
  have hBridge10 : (q11EdgeS003G003082F03LogY ^ 2) = N3.frac (8368543097039564482849) (5246403979307211062946081) := hBridge9.trans hBridge8
  have hInt11 : (3974739252003884608282790261360500801186414254173735812176249712118393942301747781237339066990557278501655002141892547114401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5246403979307211062946081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20853087828421747802893311489335278503381699173081938063780168434324586854137990554777566144088253712803555188660295204339185724771883009570401612481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41043962788293828408187172836080863388325932137494831355127284571271506216528542460782546543191574706653689249 : Int) * (8368543097039564482849 : Int) * (20853087828421747802893311489335278503381699173081938063780168434324586854137990554777566144088253712803555188660295204339185724771883009570401612481 : Int) = (343478171467125073294829708913358692213029929783227359179005445020244848739754535139479413490615664177753178429504766247474636190401 : Int) * 3974739252003884608282790261360500801186414254173735812176249712118393942301747781237339066990557278501655002141892547114401 * 5246403979307211062946081 := rfl
  have hBridge15 : (q11EdgeS003G003082F03LogP5 * (q11EdgeS003G003082F03LogY ^ 2)) = N3.frac (343478171467125073294829708913358692213029929783227359179005445020244848739754535139479413490615664177753178429504766247474636190401) (20853087828421747802893311489335278503381699173081938063780168434324586854137990554777566144088253712803555188660295204339185724771883009570401612481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20853087828421747802893311489335278503381699173081938063780168434324586854137990554777566144088253712803555188660295204339185724771883009570401612481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20853087828421747802893311489335278503381699173081938063780168434324586854137990554777566144088253712803555188660295204339185724771883009570401612481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (343478171467125073294829708913358692213029929783227359179005445020244848739754535139479413490615664177753178429504766247474636190401 : Int) * 20853087828421747802893311489335278503381699173081938063780168434324586854137990554777566144088253712803555188660295204339185724771883009570401612481 = (343478171467125073294829708913358692213029929783227359179005445020244848739754535139479413490615664177753178429504766247474636190401 : Int) * 20853087828421747802893311489335278503381699173081938063780168434324586854137990554777566144088253712803555188660295204339185724771883009570401612481 := rfl
  have hBridge19 : (q11EdgeS003G003082F03LogP5 * (q11EdgeS003G003082F03LogY ^ 2)) = q11EdgeS003G003082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082F03LogY ^ 2) 5 q11EdgeS003G003082F03LogP5 q11EdgeS003G003082F03LogP6 q11EdgeS003G003082F03LogP5_exact hBridge19
def q11EdgeS003G003082F03LogPositive : QI := ⟨((3898489824195 : Rat) / 1099511627776), ((3898489824197 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G003082F03LogPositive_exact : logPos q11EdgeS003G003082F03LogArgument q11EdgeS003G003082F03LogK = q11EdgeS003G003082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G003082F03LogArgument q11EdgeS003G003082F03LogK q11EdgeS003G003082F03LogDown q11EdgeS003G003082F03LogUp q11EdgeS003G003082F03LogY q11EdgeS003G003082F03LogH0 q11EdgeS003G003082F03LogP6 q11EdgeS003G003082F03LogPositive
    q11EdgeS003G003082F03LogDown_exact q11EdgeS003G003082F03LogUp_exact q11EdgeS003G003082F03LogY_exact q11EdgeS003G003082F03LogH0_exact q11EdgeS003G003082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082F03LogDown = N3.frac (1190991369233) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G003082F03LogUp = N3.frac (595495684617) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G003082F03LogY = N3.frac (91479741457) (2290502997009) := rfl
  have hBridge7 : q11EdgeS003G003082F03LogH0 = N3.frac (1531089039030380073424254904149448713720043823066376350500746030870059213072956146522762631609969415148943438059878759594898572) (1530274612021495574188874250623792808456769487856888287687856139165581667786172895776375540791364552223137175824628630639044385) := rfl
  have hBridge8 : q11EdgeS003G003082F03LogP6 = N3.frac (343478171467125073294829708913358692213029929783227359179005445020244848739754535139479413490615664177753178429504766247474636190401) (20853087828421747802893311489335278503381699173081938063780168434324586854137990554777566144088253712803555188660295204339185724771883009570401612481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1190991369233 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1190991369232 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G003082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2290502997009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2290502997008 rfl
  have hInt15 : (0 : Int) * 2290502997009 ≤ (91479741457 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 91479741457 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G003082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2290502997009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1530274612021495574188874250623792808456769487856888287687856139165581667786172895776375540791364552223137175824628630639044385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3505098585082020312610045775277626415532891592150468655433944681852804594564977607946032374042103638453780994938436059473158846734273244465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (91479741457 : Int) * (1531089039030380073424254904149448713720043823066376350500746030870059213072956146522762631609969415148943438059878759594898572 : Int) * (3505098585082020312610045775277626415532891592150468655433944681852804594564977607946032374042103638453780994938436059473158846734273244465 : Int) = (140063629438145751085295515304455884820190817612821961493667459389611957574194902762601335105060937761502844860434402612507179422698499404 : Int) * 2290502997009 * 1530274612021495574188874250623792808456769487856888287687856139165581667786172895776375540791364552223137175824628630639044385 := rfl
  have hBridge21 : (q11EdgeS003G003082F03LogY * q11EdgeS003G003082F03LogH0) = N3.frac (140063629438145751085295515304455884820190817612821961493667459389611957574194902762601335105060937761502844860434402612507179422698499404) (3505098585082020312610045775277626415532891592150468655433944681852804594564977607946032374042103638453780994938436059473158846734273244465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (3505098585082020312610045775277626415532891592150468655433944681852804594564977607946032374042103638453780994938436059473158846734273244465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3505098585082020312610045775277626415532891592150468655433944681852804594564977607946032374042103638453780994938436059473158846734273244465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (140063629438145751085295515304455884820190817612821961493667459389611957574194902762601335105060937761502844860434402612507179422698499404 : Int) * (3505098585082020312610045775277626415532891592150468655433944681852804594564977607946032374042103638453780994938436059473158846734273244465 : Int) = (280127258876291502170591030608911769640381635225643922987334918779223915148389805525202670210121875523005689720868805225014358845396998808 : Int) * 1 * 3505098585082020312610045775277626415532891592150468655433944681852804594564977607946032374042103638453780994938436059473158846734273244465 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G003082F03LogY * q11EdgeS003G003082F03LogH0)) = N3.frac (280127258876291502170591030608911769640381635225643922987334918779223915148389805525202670210121875523005689720868805225014358845396998808) (3505098585082020312610045775277626415532891592150468655433944681852804594564977607946032374042103638453780994938436059473158846734273244465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2290502997009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (20853087828421747802893311489335278503381699173081938063780168434324586854137990554777566144088253712803555188660295204339185724771883009570401612481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (47764060167891912912961090967803028753229474097427036154214590390559285376098790498962949836392877056969714715296538577141574963968667846277331522967496720069329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (91479741457 : Int) * (343478171467125073294829708913358692213029929783227359179005445020244848739754535139479413490615664177753178429504766247474636190401 : Int) * (47764060167891912912961090967803028753229474097427036154214590390559285376098790498962949836392877056969714715296538577141574963968667846277331522967496720069329 : Int) = (31421294321935716080093196906236621577151617143172502872744293892847226893548817152202798179695518854735197253891085316868199797863018905154257 : Int) * 2290502997009 * 20853087828421747802893311489335278503381699173081938063780168434324586854137990554777566144088253712803555188660295204339185724771883009570401612481 := rfl
  have hBridge31 : (q11EdgeS003G003082F03LogY * q11EdgeS003G003082F03LogP6) = N3.frac (31421294321935716080093196906236621577151617143172502872744293892847226893548817152202798179695518854735197253891085316868199797863018905154257) (47764060167891912912961090967803028753229474097427036154214590390559285376098790498962949836392877056969714715296538577141574963968667846277331522967496720069329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2290502997009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2290502997009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5246403979307211062946081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (91479741457 : Int) * (91479741457 : Int) * (5246403979307211062946081 : Int) = (8368543097039564482849 : Int) * 2290502997009 * 2290502997009 := rfl
  have hBridge36 : (q11EdgeS003G003082F03LogY * q11EdgeS003G003082F03LogY) = N3.frac (8368543097039564482849) (5246403979307211062946081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G003082F03LogY ^ 2) = (q11EdgeS003G003082F03LogY * q11EdgeS003G003082F03LogY) := pow_two q11EdgeS003G003082F03LogY
  have hBridge38 : (q11EdgeS003G003082F03LogY ^ 2) = N3.frac (8368543097039564482849) (5246403979307211062946081) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5246403979307211062946081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5246403979307211062946081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5246403979307211062946081 - (8368543097039564482849 : Int) * 1) * (5246403979307211062946081 : Int) = (5238035436210171498463232 : Int) * 1 * 5246403979307211062946081 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G003082F03LogY ^ 2)) = N3.frac (5238035436210171498463232) (5246403979307211062946081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (47764060167891912912961090967803028753229474097427036154214590390559285376098790498962949836392877056969714715296538577141574963968667846277331522967496720069329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5246403979307211062946081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (47687871678103260222886389377191418042650893032314124662556565396203585694397610740189286054503229736879009883449916950802527096870204229938508561976467849740288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5238035436210171498463232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (31421294321935716080093196906236621577151617143172502872744293892847226893548817152202798179695518854735197253891085316868199797863018905154257 : Int) * 5246403979307211062946081 * (47687871678103260222886389377191418042650893032314124662556565396203585694397610740189286054503229736879009883449916950802527096870204229938508561976467849740288 : Int) = (31421294321935716080093196906236621577151617143172502872744293892847226893548817152202798179695518854735197253891085316868199797863018905154257 : Int) * 47764060167891912912961090967803028753229474097427036154214590390559285376098790498962949836392877056969714715296538577141574963968667846277331522967496720069329 * (5238035436210171498463232 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G003082F03LogY * q11EdgeS003G003082F03LogP6) / ((1 : Rat) - (q11EdgeS003G003082F03LogY ^ 2))) = N3.frac (31421294321935716080093196906236621577151617143172502872744293892847226893548817152202798179695518854735197253891085316868199797863018905154257) (47687871678103260222886389377191418042650893032314124662556565396203585694397610740189286054503229736879009883449916950802527096870204229938508561976467849740288) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (47687871678103260222886389377191418042650893032314124662556565396203585694397610740189286054503229736879009883449916950802527096870204229938508561976467849740288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (23843935839051630111443194688595709021325446516157062331278282698101792847198805370094643027251614868439504941724958475401263548435102114969254280988233924870144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (31421294321935716080093196906236621577151617143172502872744293892847226893548817152202798179695518854735197253891085316868199797863018905154257 : Int) * (23843935839051630111443194688595709021325446516157062331278282698101792847198805370094643027251614868439504941724958475401263548435102114969254280988233924870144 : Int) = (31421294321935716080093196906236621577151617143172502872744293892847226893548817152202798179695518854735197253891085316868199797863018905154257 : Int) * 1 * 47687871678103260222886389377191418042650893032314124662556565396203585694397610740189286054503229736879009883449916950802527096870204229938508561976467849740288 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G003082F03LogY * q11EdgeS003G003082F03LogP6) / ((1 : Rat) - (q11EdgeS003G003082F03LogY ^ 2)))) = N3.frac (31421294321935716080093196906236621577151617143172502872744293892847226893548817152202798179695518854735197253891085316868199797863018905154257) (23843935839051630111443194688595709021325446516157062331278282698101792847198805370094643027251614868439504941724958475401263548435102114969254280988233924870144) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS003G003082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G003082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G003082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G003082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((595495684617 : Int) * 1099511627776 - (1190991369233 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G003082F03LogUp - q11EdgeS003G003082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1190991369233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1190991369233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1190991369233 : Int) = (1 : Int) * 1099511627776 * (1190991369233 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G003082F03LogUp - q11EdgeS003G003082F03LogDown) / q11EdgeS003G003082F03LogDown) = N3.frac (1) (1190991369233) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (3505098585082020312610045775277626415532891592150468655433944681852804594564977607946032374042103638453780994938436059473158846734273244465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (23843935839051630111443194688595709021325446516157062331278282698101792847198805370094643027251614868439504941724958475401263548435102114969254280988233924870144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3059971766011625864301876651703115991070098969573489665847379612923063415390513355828812521830623908116403134188036337676495488715838104754387632726823353691668480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((280127258876291502170591030608911769640381635225643922987334918779223915148389805525202670210121875523005689720868805225014358845396998808 : Int) * 23843935839051630111443194688595709021325446516157062331278282698101792847198805370094643027251614868439504941724958475401263548435102114969254280988233924870144 - (31421294321935716080093196906236621577151617143172502872744293892847226893548817152202798179695518854735197253891085316868199797863018905154257 : Int) * 3505098585082020312610045775277626415532891592150468655433944681852804594564977607946032374042103638453780994938436059473158846734273244465) * (3059971766011625864301876651703115991070098969573489665847379612923063415390513355828812521830623908116403134188036337676495488715838104754387632726823353691668480 : Int) = (244552751440405861699876333263730793113992071189921242760014416746769969458937275468315816664505028502807035048332841373822741676877137417980067509054659994508261 : Int) * 3505098585082020312610045775277626415532891592150468655433944681852804594564977607946032374042103638453780994938436059473158846734273244465 * 23843935839051630111443194688595709021325446516157062331278282698101792847198805370094643027251614868439504941724958475401263548435102114969254280988233924870144 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G003082F03LogY * q11EdgeS003G003082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G003082F03LogY * q11EdgeS003G003082F03LogP6) / ((1 : Rat) - (q11EdgeS003G003082F03LogY ^ 2))))) = N3.frac (244552751440405861699876333263730793113992071189921242760014416746769969458937275468315816664505028502807035048332841373822741676877137417980067509054659994508261) (3059971766011625864301876651703115991070098969573489665847379612923063415390513355828812521830623908116403134188036337676495488715838104754387632726823353691668480) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G003082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (3059971766011625864301876651703115991070098969573489665847379612923063415390513355828812521830623908116403134188036337676495488715838104754387632726823353691668480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (58364329643471257482564480814039535352136592284650605503985969789944904620943324200226068913090208208396971400986410859613332533184778304183724073921649049600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((244552751440405861699876333263730793113992071189921242760014416746769969458937275468315816664505028502807035048332841373822741676877137417980067509054659994508261 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 3059971766011625864301876651703115991070098969573489665847379612923063415390513355828812521830623908116403134188036337676495488715838104754387632726823353691668480) * (58364329643471257482564480814039535352136592284650605503985969789944904620943324200226068913090208208396971400986410859613332533184778304183724073921649049600000000000000000000 : Int) = (206939826249320633384947538861690290591965858551172408070363703908904063423896105040082447672321496321883976241270320520285008123529929390701197939725751091385222132231649041041 : Int) * 3059971766011625864301876651703115991070098969573489665847379612923063415390513355828812521830623908116403134188036337676495488715838104754387632726823353691668480 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G003082F03LogY * q11EdgeS003G003082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G003082F03LogY * q11EdgeS003G003082F03LogP6) / ((1 : Rat) - (q11EdgeS003G003082F03LogY ^ 2))))) + ((q11EdgeS003G003082F03LogK : Rat) * L2.lo)) = N3.frac (206939826249320633384947538861690290591965858551172408070363703908904063423896105040082447672321496321883976241270320520285008123529929390701197939725751091385222132231649041041) (58364329643471257482564480814039535352136592284650605503985969789944904620943324200226068913090208208396971400986410859613332533184778304183724073921649049600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (3505098585082020312610045775277626415532891592150468655433944681852804594564977607946032374042103638453780994938436059473158846734273244465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (23843935839051630111443194688595709021325446516157062331278282698101792847198805370094643027251614868439504941724958475401263548435102114969254280988233924870144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (9179915298034877592905629955109347973210296908720468997542138838769190246171540067486437565491871724349209402564109013029486466147514314263162898180470061075005440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((280127258876291502170591030608911769640381635225643922987334918779223915148389805525202670210121875523005689720868805225014358845396998808 : Int) * 23843935839051630111443194688595709021325446516157062331278282698101792847198805370094643027251614868439504941724958475401263548435102114969254280988233924870144 + (31421294321935716080093196906236621577151617143172502872744293892847226893548817152202798179695518854735197253891085316868199797863018905154257 : Int) * 3505098585082020312610045775277626415532891592150468655433944681852804594564977607946032374042103638453780994938436059473158846734273244465) * (9179915298034877592905629955109347973210296908720468997542138838769190246171540067486437565491871724349209402564109013029486466147514314263162898180470061075005440 : Int) = (733658254321217609294025627681693761013737831371962342686788450483137120389918123897312158026104292704575703510548042267570110526767106242454046881688536952302673 : Int) * 3505098585082020312610045775277626415532891592150468655433944681852804594564977607946032374042103638453780994938436059473158846734273244465 * 23843935839051630111443194688595709021325446516157062331278282698101792847198805370094643027251614868439504941724958475401263548435102114969254280988233924870144 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G003082F03LogY * q11EdgeS003G003082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G003082F03LogY * q11EdgeS003G003082F03LogP6) / ((1 : Rat) - (q11EdgeS003G003082F03LogY ^ 2))))) = N3.frac (733658254321217609294025627681693761013737831371962342686788450483137120389918123897312158026104292704575703510548042267570110526767106242454046881688536952302673) (9179915298034877592905629955109347973210296908720468997542138838769190246171540067486437565491871724349209402564109013029486466147514314263162898180470061075005440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (9179915298034877592905629955109347973210296908720468997542138838769190246171540067486437565491871724349209402564109013029486466147514314263162898180470061075005440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1190991369233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (9179915298034877592905629955109347973210296908720468997542138838769190246171540067486437565491871724349209402564109013029486466147514314263162898180470061075005440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((733658254321217609294025627681693761013737831371962342686788450483137120389918123897312158026104292704575703510548042267570110526767106242454046881688536952302673 : Int) * 1190991369233 + (1 : Int) * 9179915298034877592905629955109347973210296908720468997542138838769190246171540067486437565491871724349209402564109013029486466147514314263162898180470061075005440) * (9179915298034877592905629955109347973210296908720468997542138838769190246171540067486437565491871724349209402564109013029486466147514314263162898180470061075005440 : Int) = (733658254328925402595623400850470896632748581208874714296695462674452005559495555152114138530731758319663357631099260126543255824085162299560878235188690816822353 : Int) * 9179915298034877592905629955109347973210296908720468997542138838769190246171540067486437565491871724349209402564109013029486466147514314263162898180470061075005440 * 1190991369233 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G003082F03LogY * q11EdgeS003G003082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G003082F03LogY * q11EdgeS003G003082F03LogP6) / ((1 : Rat) - (q11EdgeS003G003082F03LogY ^ 2))))) + ((q11EdgeS003G003082F03LogUp - q11EdgeS003G003082F03LogDown) / q11EdgeS003G003082F03LogDown)) = N3.frac (733658254328925402595623400850470896632748581208874714296695462674452005559495555152114138530731758319663357631099260126543255824085162299560878235188690816822353) (9179915298034877592905629955109347973210296908720468997542138838769190246171540067486437565491871724349209402564109013029486466147514314263162898180470061075005440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G003082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (9179915298034877592905629955109347973210296908720468997542138838769190246171540067486437565491871724349209402564109013029486466147514314263162898180470061075005440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (175092988930413772447693442442118606056409776853951816511957909369834713862829972600678206739270624625190914202959232578839997599554334912551172221764947148800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((733658254328925402595623400850470896632748581208874714296695462674452005559495555152114138530731758319663357631099260126543255824085162299560878235188690816822353 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 9179915298034877592905629955109347973210296908720468997542138838769190246171540067486437565491871724349209402564109013029486466147514314263162898180470061075005440) * (175092988930413772447693442442118606056409776853951816511957909369834713862829972600678206739270624625190914202959232578839997599554334912551172221764947148800000000000000000000 : Int) = (620819478748108915107347613410278637455358111035113936817191264638427591771825537847851496454923671192761350269098286363765277472058337807242450860321858575146980035208557015117 : Int) * 9179915298034877592905629955109347973210296908720468997542138838769190246171540067486437565491871724349209402564109013029486466147514314263162898180470061075005440 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G003082F03LogY * q11EdgeS003G003082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G003082F03LogY * q11EdgeS003G003082F03LogP6) / ((1 : Rat) - (q11EdgeS003G003082F03LogY ^ 2))))) + ((q11EdgeS003G003082F03LogUp - q11EdgeS003G003082F03LogDown) / q11EdgeS003G003082F03LogDown)) + ((q11EdgeS003G003082F03LogK : Rat) * L2.hi)) = N3.frac (620819478748108915107347613410278637455358111035113936817191264638427591771825537847851496454923671192761350269098286363765277472058337807242450860321858575146980035208557015117) (175092988930413772447693442442118606056409776853951816511957909369834713862829972600678206739270624625190914202959232578839997599554334912551172221764947148800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (58364329643471257482564480814039535352136592284650605503985969789944904620943324200226068913090208208396971400986410859613332533184778304183724073921649049600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3898489824195 : Int) * 58364329643471257482564480814039535352136592284650605503985969789944904620943324200226068913090208208396971400986410859613332533184778304183724073921649049600000000000000000000 ≤ (206939826249320633384947538861690290591965858551172408070363703908904063423896105040082447672321496321883976241270320520285008123529929390701197939725751091385222132231649041041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37852814488616183705670872816368690003010942428752491078708500991367272129113389191550149141192608248484503617804936378175576896961326817839329933581282209361952619739339554816 rfl
  have hInt114 : (206939826249320633384947538861690290591965858551172408070363703908904063423896105040082447672321496321883976241270320520285008123529929390701197939725751091385222132231649041041 : Int) * 1099511627776 < ((3898489824195 : Int)+1) * 58364329643471257482564480814039535352136592284650605503985969789944904620943324200226068913090208208396971400986410859613332533184778304183724073921649049600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20511515154855073776893607997670845349125649855898114425277468798577632491829935008675919771897599959912467783181474481437755636223451486344394140340366840238047380260660445183 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G003082F03LogY * q11EdgeS003G003082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G003082F03LogY * q11EdgeS003G003082F03LogP6) / ((1 : Rat) - (q11EdgeS003G003082F03LogY ^ 2))))) + ((q11EdgeS003G003082F03LogK : Rat) * L2.lo))) = N3.frac (3898489824195) 1099511627776 := root129_rdn_cert (3898489824195 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (175092988930413772447693442442118606056409776853951816511957909369834713862829972600678206739270624625190914202959232578839997599554334912551172221764947148800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3898489824197 : Int)-1) * 175092988930413772447693442442118606056409776853951816511957909369834713862829972600678206739270624625190914202959232578839997599554334912551172221764947148800000000000000000000 < (620819478748108915107347613410278637455358111035113936817191264638427591771825537847851496454923671192761350269098286363765277472058337807242450860321858575146980035208557015117 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100110104271615166727221767626627370924465841935943891966874717469537151120415590122939318659196198644894392318726346191524238492705238638030798272976584597934315335396509089791 rfl
  have hInt118 : (620819478748108915107347613410278637455358111035113936817191264638427591771825537847851496454923671192761350269098286363765277472058337807242450860321858575146980035208557015117 : Int) * 1099511627776 ≤ (3898489824197 : Int) * 175092988930413772447693442442118606056409776853951816511957909369834713862829972600678206739270624625190914202959232578839997599554334912551172221764947148800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74982884658798605720471674815491235131943934918007924545083191900297562742414382477738888080074425980296521884232886387315759106849096274520373948788362550865684664603490910208 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G003082F03LogY * q11EdgeS003G003082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G003082F03LogY * q11EdgeS003G003082F03LogP6) / ((1 : Rat) - (q11EdgeS003G003082F03LogY ^ 2))))) + ((q11EdgeS003G003082F03LogUp - q11EdgeS003G003082F03LogDown) / q11EdgeS003G003082F03LogDown)) + ((q11EdgeS003G003082F03LogK : Rat) * L2.hi))) = N3.frac (3898489824197) 1099511627776 := root129_rup_cert (3898489824197 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G003082F03LogPositive.lo = N3.frac (3898489824195) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G003082F03LogPositive.hi = N3.frac (3898489824197) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3898489824195 : Int) * 1099511627776 = (3898489824195 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G003082F03LogY * q11EdgeS003G003082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G003082F03LogY * q11EdgeS003G003082F03LogP6) / ((1 : Rat) - (q11EdgeS003G003082F03LogY ^ 2))))) + ((q11EdgeS003G003082F03LogK : Rat) * L2.lo))) = q11EdgeS003G003082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3898489824197 : Int) * 1099511627776 = (3898489824197 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G003082F03LogY * q11EdgeS003G003082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G003082F03LogY * q11EdgeS003G003082F03LogP6) / ((1 : Rat) - (q11EdgeS003G003082F03LogY ^ 2))))) + ((q11EdgeS003G003082F03LogUp - q11EdgeS003G003082F03LogDown) / q11EdgeS003G003082F03LogDown)) + ((q11EdgeS003G003082F03LogK : Rat) * L2.hi))) = q11EdgeS003G003082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G003082F03LogValue : QI := ⟨((3898489824195 : Rat) / 1099511627776), ((3898489824197 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G003082F03LogValue_exact : logI q11EdgeS003G003082F03LogArgument = q11EdgeS003G003082F03LogValue := by
  refine q11LogI082_exact q11EdgeS003G003082F03LogArgument q11EdgeS003G003082F03LogK q11EdgeS003G003082F03LogPositive q11EdgeS003G003082F03LogValue q11EdgeS003G003082F03LogK_exact q11EdgeS003G003082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082F03LogArgument = N3.frac (3446385953929541077911622816982320301375961) (99427185411370758423280913475174025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (99427185411370758423280913475174025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99427185411370758423280913475174024999999 rfl
  have hInt7 : (0 : Int) * 99427185411370758423280913475174025000000 < (3446385953929541077911622816982320301375961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3446385953929541077911622816982320301375960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G003082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G003082F03LogPositive.lo = N3.frac (3898489824195) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G003082F03LogPositive.hi = N3.frac (3898489824197) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G003082F03LogValue.lo = N3.frac (3898489824195) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G003082F03LogValue.hi = N3.frac (3898489824197) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3898489824195 : Int) * 1099511627776 = (3898489824195 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G003082F03LogPositive.lo = q11EdgeS003G003082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3898489824197 : Int) * 1099511627776 = (3898489824197 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G003082F03LogPositive.hi = q11EdgeS003G003082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G003082F03AtanMagnitude : Rat := ((618399667210328520823 : Rat) / 22663279837500000000)
def q11EdgeS003G003082F03AtanReduced : Rat := ((22663279837500000000 : Rat) / 618399667210328520823)
def q11EdgeS003G003082F03AtanRatio : Rat := ((22663279837500000000 : Rat) / 618399667210328520823)
def q11EdgeS003G003082F03AtanDown : Rat := ((2518450145 : Rat) / 68719476736)
def q11EdgeS003G003082F03AtanUp : Rat := ((40295202321 : Rat) / 1099511627776)
def q11EdgeS003G003082F03AtanIndex : Nat := 0
theorem q11EdgeS003G003082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G003082F03AtanArgument = q11EdgeS003G003082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G003082F03AtanArgument = N3.frac (618399667210328520823) (22663279837500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (22663279837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22663279837499999999 rfl
  have hInt5 : (0 : Int) * 22663279837500000000 ≤ (618399667210328520823 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 618399667210328520823 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G003082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G003082F03AtanMagnitude = N3.frac (618399667210328520823) (22663279837500000000) := rfl
  have hInt8 : (22663279837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22663279837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (618399667210328520823 : Int) * 22663279837500000000 = (618399667210328520823 : Int) * 22663279837500000000 := rfl
  have hBridge11 : q11EdgeS003G003082F03AtanArgument = q11EdgeS003G003082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G003082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G003082F03AtanMagnitude = q11EdgeS003G003082F03AtanReduced := by
  have hBridge1 : q11EdgeS003G003082F03AtanMagnitude = N3.frac (618399667210328520823) (22663279837500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (22663279837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22663279837499999999 rfl
  have hInt5 : (1 : Int) * 22663279837500000000 < (618399667210328520823 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 595736387372828520822 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G003082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (22663279837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (618399667210328520823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (618399667210328520823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 22663279837500000000 * (618399667210328520823 : Int) = (22663279837500000000 : Int) * 1 * (618399667210328520823 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G003082F03AtanMagnitude) = N3.frac (22663279837500000000) (618399667210328520823) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G003082F03AtanReduced = N3.frac (22663279837500000000) (618399667210328520823) := rfl
  have hInt14 : (618399667210328520823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (618399667210328520823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (22663279837500000000 : Int) * 618399667210328520823 = (22663279837500000000 : Int) * 618399667210328520823 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G003082F03AtanMagnitude) = q11EdgeS003G003082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G003082F03AtanIndex_exact : atIdx q11EdgeS003G003082F03AtanReduced = q11EdgeS003G003082F03AtanIndex := by
  have hBridge1 : q11EdgeS003G003082F03AtanReduced = N3.frac (22663279837500000000) (618399667210328520823) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (618399667210328520823 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 618399667210328520822 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (22663279837500000000 : Int) * 8 < (1 : Int) * 618399667210328520823 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 437093428510328520822 rfl
  have hBridge13 : q11EdgeS003G003082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G003082F03AtanIndex]
theorem q11EdgeS003G003082F03AtanRatio_exact : (q11EdgeS003G003082F03AtanReduced - (q11EdgeS003G003082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G003082F03AtanReduced * ((q11EdgeS003G003082F03AtanIndex : Rat) / 4)) = q11EdgeS003G003082F03AtanRatio := by
  have hBridge1 : q11EdgeS003G003082F03AtanReduced = N3.frac (22663279837500000000) (618399667210328520823) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G003082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G003082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G003082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G003082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (618399667210328520823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (618399667210328520823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((22663279837500000000 : Int) * 1 - (0 : Int) * 618399667210328520823) * (618399667210328520823 : Int) = (22663279837500000000 : Int) * 618399667210328520823 * 1 := rfl
  have hBridge16 : (q11EdgeS003G003082F03AtanReduced - ((q11EdgeS003G003082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (22663279837500000000) (618399667210328520823) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (618399667210328520823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22663279837500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 618399667210328520823 * 1 := rfl
  have hBridge22 : (q11EdgeS003G003082F03AtanReduced * ((q11EdgeS003G003082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G003082F03AtanReduced * ((q11EdgeS003G003082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (618399667210328520823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (618399667210328520823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (22663279837500000000 : Int) * 1 * (618399667210328520823 : Int) = (22663279837500000000 : Int) * 618399667210328520823 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G003082F03AtanReduced - ((q11EdgeS003G003082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G003082F03AtanReduced * ((q11EdgeS003G003082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (22663279837500000000) (618399667210328520823) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G003082F03AtanRatio = N3.frac (22663279837500000000) (618399667210328520823) := rfl
  have hInt35 : (618399667210328520823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (618399667210328520823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (22663279837500000000 : Int) * 618399667210328520823 = (22663279837500000000 : Int) * 618399667210328520823 := rfl
  have hBridge38 : ((q11EdgeS003G003082F03AtanReduced - ((q11EdgeS003G003082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G003082F03AtanReduced * ((q11EdgeS003G003082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G003082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G003082F03AtanDown_exact : rdn q11EdgeS003G003082F03AtanRatio = q11EdgeS003G003082F03AtanDown := by
  have hBridge1 : q11EdgeS003G003082F03AtanRatio = N3.frac (22663279837500000000) (618399667210328520823) := rfl
  have hInt2 : 0 < (618399667210328520823 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (40295202320 : Int) * 618399667210328520823 ≤ (22663279837500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11768026170882090640 rfl
  have hInt4 : (22663279837500000000 : Int) * 1099511627776 < ((40295202320 : Int)+1) * 618399667210328520823 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 606631641039446430182 rfl
  have hBridge5 : (rdn q11EdgeS003G003082F03AtanRatio) = N3.frac (40295202320) 1099511627776 := root129_rdn_cert (40295202320 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G003082F03AtanDown = N3.frac (2518450145) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (40295202320 : Int) * 68719476736 = (2518450145 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G003082F03AtanRatio) = q11EdgeS003G003082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G003082F03AtanUp_exact : rup q11EdgeS003G003082F03AtanRatio = q11EdgeS003G003082F03AtanUp := by
  have hBridge1 : q11EdgeS003G003082F03AtanRatio = N3.frac (22663279837500000000) (618399667210328520823) := rfl
  have hInt2 : 0 < (618399667210328520823 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((40295202321 : Int)-1) * 618399667210328520823 < (22663279837500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11768026170882090639 rfl
  have hInt4 : (22663279837500000000 : Int) * 1099511627776 ≤ (40295202321 : Int) * 618399667210328520823 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 606631641039446430183 rfl
  have hBridge5 : (rup q11EdgeS003G003082F03AtanRatio) = N3.frac (40295202321) 1099511627776 := root129_rup_cert (40295202321 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G003082F03AtanUp = N3.frac (40295202321) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (40295202321 : Int) * 1099511627776 = (40295202321 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G003082F03AtanRatio) = q11EdgeS003G003082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G003082F03AtanH0 : Rat := ((1626811949039265595114620903607080213425571467017774882924654578691471480025851482996220844494642254456288510593 : Rat) / (693 * 2 ^ 360))
def q11EdgeS003G003082F03AtanH1 : Rat := ((114789178074233337384634287305782549769295252285212724949272650227404873036720514939441471 : Rat) / (693 * 2 ^ 288))
def q11EdgeS003G003082F03AtanH2 : Rat := ((72911476153918354588076635925072440312718601666118583370637533517573 : Rat) / (3465 * 2 ^ 216))
def q11EdgeS003G003082F03AtanH3 : Rat := ((2205470001984570634848354417258648816937453759 : Rat) / (693 * 2 ^ 144))
def q11EdgeS003G003082F03AtanH4 : Rat := ((51888947991370442661431 : Rat) / (99 * 2 ^ 72))
def q11EdgeS003G003082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G003082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G003082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G003082F03AtanP1 : Rat := ((6342591132850521025 : Rat) / (1 * 2 ^ 72))
def q11EdgeS003G003082F03AtanP2 : Rat := ((40228462278514055646212486613967050625 : Rat) / (1 * 2 ^ 144))
def q11EdgeS003G003082F03AtanP3 : Rat := ((255152688135914916450317457070539804117030092713801890625 : Rat) / (1 * 2 ^ 216))
def q11EdgeS003G003082F03AtanP4 : Rat := ((1618329177293828285629168115852509825208721167724613339893746753161312890625 : Rat) / (1 * 2 ^ 288))
def q11EdgeS003G003082F03AtanP5 : Rat := ((10264400289937114033421678291810590273103900332829909554251315034429838985144592767580087890625 : Rat) / (1 * 2 ^ 360))
def q11EdgeS003G003082F03AtanP6 : Rat := ((65102894262983456561660699763442448167845248710554192045732799461452092994047150769634941368748514059824462890625 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS003G003082F03AtanH6_exact : hsum (-q11EdgeS003G003082F03AtanDown ^ 2) 6 0 = q11EdgeS003G003082F03AtanH6 := by
  have hBridge1 : q11EdgeS003G003082F03AtanDown = N3.frac (2518450145) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2518450145 : Int) * (2518450145 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (6342591132850521025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G003082F03AtanDown * q11EdgeS003G003082F03AtanDown) = N3.frac (6342591132850521025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F03AtanDown ^ 2) = (q11EdgeS003G003082F03AtanDown * q11EdgeS003G003082F03AtanDown) := pow_two q11EdgeS003G003082F03AtanDown
  have hBridge8 : (q11EdgeS003G003082F03AtanDown ^ 2) = N3.frac (6342591132850521025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082F03AtanDown ^ 2)) = N3.frac (-6342591132850521025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6342591132850521025) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G003082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G003082F03AtanH5_exact : hsum (-q11EdgeS003G003082F03AtanDown ^ 2) 5 1 = q11EdgeS003G003082F03AtanH5 := by
  have hBridge1 : q11EdgeS003G003082F03AtanDown = N3.frac (2518450145) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2518450145 : Int) * (2518450145 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (6342591132850521025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G003082F03AtanDown * q11EdgeS003G003082F03AtanDown) = N3.frac (6342591132850521025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F03AtanDown ^ 2) = (q11EdgeS003G003082F03AtanDown * q11EdgeS003G003082F03AtanDown) := pow_two q11EdgeS003G003082F03AtanDown
  have hBridge8 : (q11EdgeS003G003082F03AtanDown ^ 2) = N3.frac (6342591132850521025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082F03AtanDown ^ 2)) = N3.frac (-6342591132850521025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6342591132850521025) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6342591132850521025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G003082F03AtanDown ^ 2)) * q11EdgeS003G003082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G003082F03AtanDown ^ 2)) * q11EdgeS003G003082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G003082F03AtanDown ^ 2)) * q11EdgeS003G003082F03AtanH6)) = q11EdgeS003G003082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082F03AtanDown ^ 2) 5 0 q11EdgeS003G003082F03AtanH6 q11EdgeS003G003082F03AtanH5 q11EdgeS003G003082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_40877ca8a147713e : q11EdgeS003G003082F03AtanH4 = N3.frac (51888947991370442661431) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS003G003082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082F03AtanH4_exact : hsum (-q11EdgeS003G003082F03AtanDown ^ 2) 4 2 = q11EdgeS003G003082F03AtanH4 := by
  have hBridge1 : q11EdgeS003G003082F03AtanDown = N3.frac (2518450145) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2518450145 : Int) * (2518450145 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (6342591132850521025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G003082F03AtanDown * q11EdgeS003G003082F03AtanDown) = N3.frac (6342591132850521025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F03AtanDown ^ 2) = (q11EdgeS003G003082F03AtanDown * q11EdgeS003G003082F03AtanDown) := pow_two q11EdgeS003G003082F03AtanDown
  have hBridge8 : (q11EdgeS003G003082F03AtanDown ^ 2) = N3.frac (6342591132850521025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082F03AtanDown ^ 2)) = N3.frac (-6342591132850521025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6342591132850521025) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082F03AtanH4 = N3.frac (51888947991370442661431) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_40877ca8a147713e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6342591132850521025 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-6342591132850521025 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G003082F03AtanDown ^ 2)) * q11EdgeS003G003082F03AtanH5) = N3.frac (-6342591132850521025) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-6342591132850521025 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51888947991370442661431 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G003082F03AtanDown ^ 2)) * q11EdgeS003G003082F03AtanH5)) = N3.frac (51888947991370442661431) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51888947991370442661431 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51888947991370442661431 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G003082F03AtanDown ^ 2)) * q11EdgeS003G003082F03AtanH5)) = q11EdgeS003G003082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082F03AtanDown ^ 2) 4 1 q11EdgeS003G003082F03AtanH5 q11EdgeS003G003082F03AtanH4 q11EdgeS003G003082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3db9c81ba160d6d6 : q11EdgeS003G003082F03AtanH3 = N3.frac (2205470001984570634848354417258648816937453759) (((693 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS003G003082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082F03AtanH3_exact : hsum (-q11EdgeS003G003082F03AtanDown ^ 2) 3 3 = q11EdgeS003G003082F03AtanH3 := by
  have hBridge1 : q11EdgeS003G003082F03AtanDown = N3.frac (2518450145) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2518450145 : Int) * (2518450145 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (6342591132850521025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G003082F03AtanDown * q11EdgeS003G003082F03AtanDown) = N3.frac (6342591132850521025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F03AtanDown ^ 2) = (q11EdgeS003G003082F03AtanDown * q11EdgeS003G003082F03AtanDown) := pow_two q11EdgeS003G003082F03AtanDown
  have hBridge8 : (q11EdgeS003G003082F03AtanDown ^ 2) = N3.frac (6342591132850521025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082F03AtanDown ^ 2)) = N3.frac (-6342591132850521025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6342591132850521025) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082F03AtanH3 = N3.frac (2205470001984570634848354417258648816937453759) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_3db9c81ba160d6d6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082F03AtanH4 = N3.frac (51888947991370442661431) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_40877ca8a147713e
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-6342591132850521025 : Int) * (51888947991370442661431 : Int) * (((99 * 2 ^ 144 : Nat) : Int) : Int) = (-329110381423008023383098819076996022086775 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G003082F03AtanDown ^ 2)) * q11EdgeS003G003082F03AtanH4) = N3.frac (-329110381423008023383098819076996022086775) (((99 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 144 : Nat) : Int) + (-329110381423008023383098819076996022086775 : Int) * 7) * (((693 * 2 ^ 144 : Nat) : Int) : Int) = (2205470001984570634848354417258648816937453759 : Int) * 7 * ((99 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G003082F03AtanDown ^ 2)) * q11EdgeS003G003082F03AtanH4)) = N3.frac (2205470001984570634848354417258648816937453759) (((693 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (2205470001984570634848354417258648816937453759 : Int) * ((693 * 2 ^ 144 : Nat) : Int) = (2205470001984570634848354417258648816937453759 : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G003082F03AtanDown ^ 2)) * q11EdgeS003G003082F03AtanH4)) = q11EdgeS003G003082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082F03AtanDown ^ 2) 3 2 q11EdgeS003G003082F03AtanH4 q11EdgeS003G003082F03AtanH3 q11EdgeS003G003082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ed2476d5ce055bc3 : q11EdgeS003G003082F03AtanH2 = N3.frac (72911476153918354588076635925072440312718601666118583370637533517573) (((3465 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS003G003082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082F03AtanH2_exact : hsum (-q11EdgeS003G003082F03AtanDown ^ 2) 2 4 = q11EdgeS003G003082F03AtanH2 := by
  have hBridge1 : q11EdgeS003G003082F03AtanDown = N3.frac (2518450145) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2518450145 : Int) * (2518450145 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (6342591132850521025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G003082F03AtanDown * q11EdgeS003G003082F03AtanDown) = N3.frac (6342591132850521025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F03AtanDown ^ 2) = (q11EdgeS003G003082F03AtanDown * q11EdgeS003G003082F03AtanDown) := pow_two q11EdgeS003G003082F03AtanDown
  have hBridge8 : (q11EdgeS003G003082F03AtanDown ^ 2) = N3.frac (6342591132850521025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082F03AtanDown ^ 2)) = N3.frac (-6342591132850521025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6342591132850521025) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082F03AtanH2 = N3.frac (72911476153918354588076635925072440312718601666118583370637533517573) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_ed2476d5ce055bc3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082F03AtanH3 = N3.frac (2205470001984570634848354417258648816937453759) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_3db9c81ba160d6d6
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-6342591132850521025 : Int) * (2205470001984570634848354417258648816937453759 : Int) * (((693 * 2 ^ 216 : Nat) : Int) : Int) = (-13988394478355158716111451942233856855139889292390145719994782975 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G003082F03AtanDown ^ 2)) * q11EdgeS003G003082F03AtanH3) = N3.frac (-13988394478355158716111451942233856855139889292390145719994782975) (((693 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 216 : Nat) : Int) + (-13988394478355158716111451942233856855139889292390145719994782975 : Int) * 5) * (((3465 * 2 ^ 216 : Nat) : Int) : Int) = (72911476153918354588076635925072440312718601666118583370637533517573 : Int) * 5 * ((693 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G003082F03AtanDown ^ 2)) * q11EdgeS003G003082F03AtanH3)) = N3.frac (72911476153918354588076635925072440312718601666118583370637533517573) (((3465 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (72911476153918354588076635925072440312718601666118583370637533517573 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) = (72911476153918354588076635925072440312718601666118583370637533517573 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G003082F03AtanDown ^ 2)) * q11EdgeS003G003082F03AtanH3)) = q11EdgeS003G003082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082F03AtanDown ^ 2) 2 3 q11EdgeS003G003082F03AtanH3 q11EdgeS003G003082F03AtanH2 q11EdgeS003G003082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c7b2c9d3ac68f6b8 : q11EdgeS003G003082F03AtanH1 = N3.frac (114789178074233337384634287305782549769295252285212724949272650227404873036720514939441471) (((693 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS003G003082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082F03AtanH1_exact : hsum (-q11EdgeS003G003082F03AtanDown ^ 2) 1 5 = q11EdgeS003G003082F03AtanH1 := by
  have hBridge1 : q11EdgeS003G003082F03AtanDown = N3.frac (2518450145) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2518450145 : Int) * (2518450145 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (6342591132850521025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G003082F03AtanDown * q11EdgeS003G003082F03AtanDown) = N3.frac (6342591132850521025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F03AtanDown ^ 2) = (q11EdgeS003G003082F03AtanDown * q11EdgeS003G003082F03AtanDown) := pow_two q11EdgeS003G003082F03AtanDown
  have hBridge8 : (q11EdgeS003G003082F03AtanDown ^ 2) = N3.frac (6342591132850521025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082F03AtanDown ^ 2)) = N3.frac (-6342591132850521025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6342591132850521025) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082F03AtanH1 = N3.frac (114789178074233337384634287305782549769295252285212724949272650227404873036720514939441471) (((693 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_c7b2c9d3ac68f6b8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082F03AtanH2 = N3.frac (72911476153918354588076635925072440312718601666118583370637533517573) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_ed2476d5ce055bc3
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-6342591132850521025 : Int) * (72911476153918354588076635925072440312718601666118583370637533517573 : Int) * (((693 * 2 ^ 288 : Nat) : Int) : Int) = (-92489536427376953259012016133064293910118548974597779474528434914970773174694808694465 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G003082F03AtanDown ^ 2)) * q11EdgeS003G003082F03AtanH2) = N3.frac (-92489536427376953259012016133064293910118548974597779474528434914970773174694808694465) (((693 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 288 : Nat) : Int) + (-92489536427376953259012016133064293910118548974597779474528434914970773174694808694465 : Int) * 3) * (((693 * 2 ^ 288 : Nat) : Int) : Int) = (114789178074233337384634287305782549769295252285212724949272650227404873036720514939441471 : Int) * 3 * ((693 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G003082F03AtanDown ^ 2)) * q11EdgeS003G003082F03AtanH2)) = N3.frac (114789178074233337384634287305782549769295252285212724949272650227404873036720514939441471) (((693 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (114789178074233337384634287305782549769295252285212724949272650227404873036720514939441471 : Int) * ((693 * 2 ^ 288 : Nat) : Int) = (114789178074233337384634287305782549769295252285212724949272650227404873036720514939441471 : Int) * ((693 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G003082F03AtanDown ^ 2)) * q11EdgeS003G003082F03AtanH2)) = q11EdgeS003G003082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082F03AtanDown ^ 2) 1 4 q11EdgeS003G003082F03AtanH2 q11EdgeS003G003082F03AtanH1 q11EdgeS003G003082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6bc4f79b489c083b : q11EdgeS003G003082F03AtanH0 = N3.frac (1626811949039265595114620903607080213425571467017774882924654578691471480025851482996220844494642254456288510593) (((693 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS003G003082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082F03AtanH0_exact : hsum (-q11EdgeS003G003082F03AtanDown ^ 2) 0 6 = q11EdgeS003G003082F03AtanH0 := by
  have hBridge1 : q11EdgeS003G003082F03AtanDown = N3.frac (2518450145) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2518450145 : Int) * (2518450145 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (6342591132850521025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G003082F03AtanDown * q11EdgeS003G003082F03AtanDown) = N3.frac (6342591132850521025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F03AtanDown ^ 2) = (q11EdgeS003G003082F03AtanDown * q11EdgeS003G003082F03AtanDown) := pow_two q11EdgeS003G003082F03AtanDown
  have hBridge8 : (q11EdgeS003G003082F03AtanDown ^ 2) = N3.frac (6342591132850521025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082F03AtanDown ^ 2)) = N3.frac (-6342591132850521025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6342591132850521025) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082F03AtanH0 = N3.frac (1626811949039265595114620903607080213425571467017774882924654578691471480025851482996220844494642254456288510593) (((693 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_6bc4f79b489c083b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082F03AtanH1 = N3.frac (114789178074233337384634287305782549769295252285212724949272650227404873036720514939441471) (((693 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_c7b2c9d3ac68f6b8
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-6342591132850521025 : Int) * (114789178074233337384634287305782549769295252285212724949272650227404873036720514939441471 : Int) * (((693 * 2 ^ 360 : Nat) : Int) : Int) = (-728060823000831812789149967930346545776539375690787475498064580349374378572168324122561386002456744842427775 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G003082F03AtanDown ^ 2)) * q11EdgeS003G003082F03AtanH1) = N3.frac (-728060823000831812789149967930346545776539375690787475498064580349374378572168324122561386002456744842427775) (((693 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 360 : Nat) : Int) + (-728060823000831812789149967930346545776539375690787475498064580349374378572168324122561386002456744842427775 : Int) * 1) * (((693 * 2 ^ 360 : Nat) : Int) : Int) = (1626811949039265595114620903607080213425571467017774882924654578691471480025851482996220844494642254456288510593 : Int) * 1 * ((693 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G003082F03AtanDown ^ 2)) * q11EdgeS003G003082F03AtanH1)) = N3.frac (1626811949039265595114620903607080213425571467017774882924654578691471480025851482996220844494642254456288510593) (((693 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1626811949039265595114620903607080213425571467017774882924654578691471480025851482996220844494642254456288510593 : Int) * ((693 * 2 ^ 360 : Nat) : Int) = (1626811949039265595114620903607080213425571467017774882924654578691471480025851482996220844494642254456288510593 : Int) * ((693 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G003082F03AtanDown ^ 2)) * q11EdgeS003G003082F03AtanH1)) = q11EdgeS003G003082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082F03AtanDown ^ 2) 0 5 q11EdgeS003G003082F03AtanH1 q11EdgeS003G003082F03AtanH0 q11EdgeS003G003082F03AtanH1_exact hBridge33
theorem q11EdgeS003G003082F03AtanP0_exact : (q11EdgeS003G003082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G003082F03AtanP0 := by
  have hBridge1 : q11EdgeS003G003082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G003082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f2e7496bab5a5503 : q11EdgeS003G003082F03AtanP1 = N3.frac (6342591132850521025) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS003G003082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082F03AtanP1_exact : (q11EdgeS003G003082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G003082F03AtanP1 := by
  have hBridge1 : q11EdgeS003G003082F03AtanP1 = N3.frac (6342591132850521025) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_f2e7496bab5a5503
  have hBridge2 : q11EdgeS003G003082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G003082F03AtanDown = N3.frac (2518450145) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2518450145 : Int) * (2518450145 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (6342591132850521025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G003082F03AtanDown * q11EdgeS003G003082F03AtanDown) = N3.frac (6342591132850521025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082F03AtanDown ^ 2) = (q11EdgeS003G003082F03AtanDown * q11EdgeS003G003082F03AtanDown) := pow_two q11EdgeS003G003082F03AtanDown
  have hBridge10 : (q11EdgeS003G003082F03AtanDown ^ 2) = N3.frac (6342591132850521025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6342591132850521025 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (6342591132850521025 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082F03AtanP0 * (q11EdgeS003G003082F03AtanDown ^ 2)) = N3.frac (6342591132850521025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6342591132850521025 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (6342591132850521025 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082F03AtanP0 * (q11EdgeS003G003082F03AtanDown ^ 2)) = q11EdgeS003G003082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082F03AtanDown ^ 2) 0 q11EdgeS003G003082F03AtanP0 q11EdgeS003G003082F03AtanP1 q11EdgeS003G003082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7b7a280226e97957 : q11EdgeS003G003082F03AtanP2 = N3.frac (40228462278514055646212486613967050625) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS003G003082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082F03AtanP2_exact : (q11EdgeS003G003082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G003082F03AtanP2 := by
  have hBridge1 : q11EdgeS003G003082F03AtanP2 = N3.frac (40228462278514055646212486613967050625) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_7b7a280226e97957
  have hBridge2 : q11EdgeS003G003082F03AtanP1 = N3.frac (6342591132850521025) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_f2e7496bab5a5503
  have hBridge3 : q11EdgeS003G003082F03AtanDown = N3.frac (2518450145) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2518450145 : Int) * (2518450145 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (6342591132850521025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G003082F03AtanDown * q11EdgeS003G003082F03AtanDown) = N3.frac (6342591132850521025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082F03AtanDown ^ 2) = (q11EdgeS003G003082F03AtanDown * q11EdgeS003G003082F03AtanDown) := pow_two q11EdgeS003G003082F03AtanDown
  have hBridge10 : (q11EdgeS003G003082F03AtanDown ^ 2) = N3.frac (6342591132850521025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6342591132850521025 : Int) * (6342591132850521025 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (40228462278514055646212486613967050625 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082F03AtanP1 * (q11EdgeS003G003082F03AtanDown ^ 2)) = N3.frac (40228462278514055646212486613967050625) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (40228462278514055646212486613967050625 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (40228462278514055646212486613967050625 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082F03AtanP1 * (q11EdgeS003G003082F03AtanDown ^ 2)) = q11EdgeS003G003082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082F03AtanDown ^ 2) 1 q11EdgeS003G003082F03AtanP1 q11EdgeS003G003082F03AtanP2 q11EdgeS003G003082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b94129f7db2f908d : q11EdgeS003G003082F03AtanP3 = N3.frac (255152688135914916450317457070539804117030092713801890625) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS003G003082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082F03AtanP3_exact : (q11EdgeS003G003082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G003082F03AtanP3 := by
  have hBridge1 : q11EdgeS003G003082F03AtanP3 = N3.frac (255152688135914916450317457070539804117030092713801890625) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_b94129f7db2f908d
  have hBridge2 : q11EdgeS003G003082F03AtanP2 = N3.frac (40228462278514055646212486613967050625) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_7b7a280226e97957
  have hBridge3 : q11EdgeS003G003082F03AtanDown = N3.frac (2518450145) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2518450145 : Int) * (2518450145 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (6342591132850521025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G003082F03AtanDown * q11EdgeS003G003082F03AtanDown) = N3.frac (6342591132850521025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082F03AtanDown ^ 2) = (q11EdgeS003G003082F03AtanDown * q11EdgeS003G003082F03AtanDown) := pow_two q11EdgeS003G003082F03AtanDown
  have hBridge10 : (q11EdgeS003G003082F03AtanDown ^ 2) = N3.frac (6342591132850521025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (40228462278514055646212486613967050625 : Int) * (6342591132850521025 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (255152688135914916450317457070539804117030092713801890625 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082F03AtanP2 * (q11EdgeS003G003082F03AtanDown ^ 2)) = N3.frac (255152688135914916450317457070539804117030092713801890625) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (255152688135914916450317457070539804117030092713801890625 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (255152688135914916450317457070539804117030092713801890625 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082F03AtanP2 * (q11EdgeS003G003082F03AtanDown ^ 2)) = q11EdgeS003G003082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082F03AtanDown ^ 2) 2 q11EdgeS003G003082F03AtanP2 q11EdgeS003G003082F03AtanP3 q11EdgeS003G003082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8c6bdf0cf655b2e5 : q11EdgeS003G003082F03AtanP4 = N3.frac (1618329177293828285629168115852509825208721167724613339893746753161312890625) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS003G003082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082F03AtanP4_exact : (q11EdgeS003G003082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G003082F03AtanP4 := by
  have hBridge1 : q11EdgeS003G003082F03AtanP4 = N3.frac (1618329177293828285629168115852509825208721167724613339893746753161312890625) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_8c6bdf0cf655b2e5
  have hBridge2 : q11EdgeS003G003082F03AtanP3 = N3.frac (255152688135914916450317457070539804117030092713801890625) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_b94129f7db2f908d
  have hBridge3 : q11EdgeS003G003082F03AtanDown = N3.frac (2518450145) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2518450145 : Int) * (2518450145 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (6342591132850521025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G003082F03AtanDown * q11EdgeS003G003082F03AtanDown) = N3.frac (6342591132850521025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082F03AtanDown ^ 2) = (q11EdgeS003G003082F03AtanDown * q11EdgeS003G003082F03AtanDown) := pow_two q11EdgeS003G003082F03AtanDown
  have hBridge10 : (q11EdgeS003G003082F03AtanDown ^ 2) = N3.frac (6342591132850521025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (255152688135914916450317457070539804117030092713801890625 : Int) * (6342591132850521025 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (1618329177293828285629168115852509825208721167724613339893746753161312890625 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082F03AtanP3 * (q11EdgeS003G003082F03AtanDown ^ 2)) = N3.frac (1618329177293828285629168115852509825208721167724613339893746753161312890625) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1618329177293828285629168115852509825208721167724613339893746753161312890625 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (1618329177293828285629168115852509825208721167724613339893746753161312890625 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082F03AtanP3 * (q11EdgeS003G003082F03AtanDown ^ 2)) = q11EdgeS003G003082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082F03AtanDown ^ 2) 3 q11EdgeS003G003082F03AtanP3 q11EdgeS003G003082F03AtanP4 q11EdgeS003G003082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a1b9f69c0cec6b55 : q11EdgeS003G003082F03AtanP5 = N3.frac (10264400289937114033421678291810590273103900332829909554251315034429838985144592767580087890625) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS003G003082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082F03AtanP5_exact : (q11EdgeS003G003082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G003082F03AtanP5 := by
  have hBridge1 : q11EdgeS003G003082F03AtanP5 = N3.frac (10264400289937114033421678291810590273103900332829909554251315034429838985144592767580087890625) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_a1b9f69c0cec6b55
  have hBridge2 : q11EdgeS003G003082F03AtanP4 = N3.frac (1618329177293828285629168115852509825208721167724613339893746753161312890625) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_8c6bdf0cf655b2e5
  have hBridge3 : q11EdgeS003G003082F03AtanDown = N3.frac (2518450145) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2518450145 : Int) * (2518450145 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (6342591132850521025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G003082F03AtanDown * q11EdgeS003G003082F03AtanDown) = N3.frac (6342591132850521025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082F03AtanDown ^ 2) = (q11EdgeS003G003082F03AtanDown * q11EdgeS003G003082F03AtanDown) := pow_two q11EdgeS003G003082F03AtanDown
  have hBridge10 : (q11EdgeS003G003082F03AtanDown ^ 2) = N3.frac (6342591132850521025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1618329177293828285629168115852509825208721167724613339893746753161312890625 : Int) * (6342591132850521025 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (10264400289937114033421678291810590273103900332829909554251315034429838985144592767580087890625 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082F03AtanP4 * (q11EdgeS003G003082F03AtanDown ^ 2)) = N3.frac (10264400289937114033421678291810590273103900332829909554251315034429838985144592767580087890625) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10264400289937114033421678291810590273103900332829909554251315034429838985144592767580087890625 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (10264400289937114033421678291810590273103900332829909554251315034429838985144592767580087890625 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082F03AtanP4 * (q11EdgeS003G003082F03AtanDown ^ 2)) = q11EdgeS003G003082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082F03AtanDown ^ 2) 4 q11EdgeS003G003082F03AtanP4 q11EdgeS003G003082F03AtanP5 q11EdgeS003G003082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_dbf458dad30b1bcd : q11EdgeS003G003082F03AtanP6 = N3.frac (65102894262983456561660699763442448167845248710554192045732799461452092994047150769634941368748514059824462890625) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS003G003082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082F03AtanP6_exact : (q11EdgeS003G003082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G003082F03AtanP6 := by
  have hBridge1 : q11EdgeS003G003082F03AtanP6 = N3.frac (65102894262983456561660699763442448167845248710554192045732799461452092994047150769634941368748514059824462890625) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_dbf458dad30b1bcd
  have hBridge2 : q11EdgeS003G003082F03AtanP5 = N3.frac (10264400289937114033421678291810590273103900332829909554251315034429838985144592767580087890625) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_a1b9f69c0cec6b55
  have hBridge3 : q11EdgeS003G003082F03AtanDown = N3.frac (2518450145) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2518450145 : Int) * (2518450145 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (6342591132850521025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G003082F03AtanDown * q11EdgeS003G003082F03AtanDown) = N3.frac (6342591132850521025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082F03AtanDown ^ 2) = (q11EdgeS003G003082F03AtanDown * q11EdgeS003G003082F03AtanDown) := pow_two q11EdgeS003G003082F03AtanDown
  have hBridge10 : (q11EdgeS003G003082F03AtanDown ^ 2) = N3.frac (6342591132850521025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10264400289937114033421678291810590273103900332829909554251315034429838985144592767580087890625 : Int) * (6342591132850521025 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (65102894262983456561660699763442448167845248710554192045732799461452092994047150769634941368748514059824462890625 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082F03AtanP5 * (q11EdgeS003G003082F03AtanDown ^ 2)) = N3.frac (65102894262983456561660699763442448167845248710554192045732799461452092994047150769634941368748514059824462890625) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (65102894262983456561660699763442448167845248710554192045732799461452092994047150769634941368748514059824462890625 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (65102894262983456561660699763442448167845248710554192045732799461452092994047150769634941368748514059824462890625 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082F03AtanP5 * (q11EdgeS003G003082F03AtanDown ^ 2)) = q11EdgeS003G003082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082F03AtanDown ^ 2) 5 q11EdgeS003G003082F03AtanP5 q11EdgeS003G003082F03AtanP6 q11EdgeS003G003082F03AtanP5_exact hBridge19
def q11EdgeS003G003082F03AtanSeries : QI := ⟨((251520710871726094001970682503261306015524108315750582066465430969264935071672935707132393804688047031124999250416390255594441126219007965154155 : Rat) / (9009 * 2 ^ 468)), ((251520710877970839547800621156937860435857777380235033081906897271074235138388207540478238592996211343049883461633234082146510057508942453519509 : Rat) / (9009 * 2 ^ 468))⟩
def q11EdgeS003G003082F03AtanShifted : QI := ⟨((251520710871726094001970682503261306015524108315750582066465430969264935071672935707132393804688047031124999250416390255594441126219007965154155 : Rat) / (9009 * 2 ^ 468)), ((251520710877970839547800621156937860435857777380235033081906897271074235138388207540478238592996211343049883461633234082146510057508942453519509 : Rat) / (9009 * 2 ^ 468))⟩
def q11EdgeS003G003082F03AtanPositive : QI := ⟨((1004584698303855053885735197008638744260059375974691755304297667633609299412662794630053337040357839717931169101902803612945160710399688047651417581823723430267 : Rat) / (859165191650390625 * 2 ^ 468)), ((1004584698304450599232964276169814341648549263924333583906516990546669136564068114170714851083887510947818073324366042321490886467072069773574341676854447054469 : Rat) / (859165191650390625 * 2 ^ 468))⟩
def q11EdgeS003G003082F03AtanValue : QI := ⟨((1686831649441 : Rat) / 1099511627776), ((1686831649443 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e82439e55d66ec6a : q11EdgeS003G003082F03AtanSeries.lo = N3.frac (251520710871726094001970682503261306015524108315750582066465430969264935071672935707132393804688047031124999250416390255594441126219007965154155) (((9009 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G003082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e47e78fcebb76f01 : q11EdgeS003G003082F03AtanSeries.hi = N3.frac (251520710877970839547800621156937860435857777380235033081906897271074235138388207540478238592996211343049883461633234082146510057508942453519509) (((9009 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G003082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082F03AtanSeries_exact : atser q11EdgeS003G003082F03AtanRatio = q11EdgeS003G003082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G003082F03AtanRatio q11EdgeS003G003082F03AtanDown q11EdgeS003G003082F03AtanUp q11EdgeS003G003082F03AtanH0 q11EdgeS003G003082F03AtanP6 q11EdgeS003G003082F03AtanSeries
    q11EdgeS003G003082F03AtanDown_exact q11EdgeS003G003082F03AtanUp_exact q11EdgeS003G003082F03AtanH0_exact q11EdgeS003G003082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082F03AtanDown = N3.frac (2518450145) (68719476736) := rfl
  have hBridge5 : q11EdgeS003G003082F03AtanUp = N3.frac (40295202321) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G003082F03AtanH0 = N3.frac (1626811949039265595114620903607080213425571467017774882924654578691471480025851482996220844494642254456288510593) (((693 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_6bc4f79b489c083b
  have hBridge7 : q11EdgeS003G003082F03AtanP6 = N3.frac (65102894262983456561660699763442448167845248710554192045732799461452092994047150769634941368748514059824462890625) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_dbf458dad30b1bcd
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt10 : (0 : Int) * 68719476736 ≤ (2518450145 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2518450145 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G003082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (2518450145 : Int) * (1626811949039265595114620903607080213425571467017774882924654578691471480025851482996220844494642254456288510593 : Int) * (((693 * 2 ^ 396 : Nat) : Int) : Int) = (4097044788945671048709928306309282186528261407818777871478954347780450259134470271100297420269554237458566695664774885985 : Int) * 68719476736 * ((693 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G003082F03AtanDown * q11EdgeS003G003082F03AtanH0) = N3.frac (4097044788945671048709928306309282186528261407818777871478954347780450259134470271100297420269554237458566695664774885985) (((693 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2518450145 : Int) * (65102894262983456561660699763442448167845248710554192045732799461452092994047150769634941368748514059824462890625 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (163958393496530354310315590760043099287464850952656267987933615434949945511411530992623979687191193702499457241441650390625 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G003082F03AtanDown * q11EdgeS003G003082F03AtanP6) = N3.frac (163958393496530354310315590760043099287464850952656267987933615434949945511411530992623979687191193702499457241441650390625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (163958393496530354310315590760043099287464850952656267987933615434949945511411530992623979687191193702499457241441650390625 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (163958393496530354310315590760043099287464850952656267987933615434949945511411530992623979687191193702499457241441650390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G003082F03AtanDown * q11EdgeS003G003082F03AtanP6) / (13 : Rat)) = N3.frac (163958393496530354310315590760043099287464850952656267987933615434949945511411530992623979687191193702499457241441650390625) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((4097044788945671048709928306309282186528261407818777871478954347780450259134470271100297420269554237458566695664774885985 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (163958393496530354310315590760043099287464850952656267987933615434949945511411530992623979687191193702499457241441650390625 : Int) * ((693 * 2 ^ 396 : Nat) : Int)) * (((9009 * 2 ^ 468 : Nat) : Int) : Int) = (251520710871726094001970682503261306015524108315750582066465430969264935071672935707132393804688047031124999250416390255594441126219007965154155 : Int) * ((693 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G003082F03AtanDown * q11EdgeS003G003082F03AtanH0) - ((q11EdgeS003G003082F03AtanDown * q11EdgeS003G003082F03AtanP6) / (13 : Rat))) = N3.frac (251520710871726094001970682503261306015524108315750582066465430969264935071672935707132393804688047031124999250416390255594441126219007965154155) (((9009 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((4097044788945671048709928306309282186528261407818777871478954347780450259134470271100297420269554237458566695664774885985 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (163958393496530354310315590760043099287464850952656267987933615434949945511411530992623979687191193702499457241441650390625 : Int) * ((693 * 2 ^ 396 : Nat) : Int)) * (((9009 * 2 ^ 468 : Nat) : Int) : Int) = (251520710871726094229217015889452377089621517109170317678891714389646522502948926699973018283504428986901835096863384727258688862857135406560405 : Int) * ((693 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G003082F03AtanDown * q11EdgeS003G003082F03AtanH0) + ((q11EdgeS003G003082F03AtanDown * q11EdgeS003G003082F03AtanP6) / (13 : Rat))) = N3.frac (251520710871726094229217015889452377089621517109170317678891714389646522502948926699973018283504428986901835096863384727258688862857135406560405) (((9009 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((40295202321 : Int) * 68719476736 - (2518450145 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge43 : (q11EdgeS003G003082F03AtanUp - q11EdgeS003G003082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((251520710871726094229217015889452377089621517109170317678891714389646522502948926699973018283504428986901835096863384727258688862857135406560405 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 468 : Nat) : Int)) * (((9009 * 2 ^ 468 : Nat) : Int) : Int) = (251520710877970839547800621156937860435857777380235033081906897271074235138388207540478238592996211343049883461633234082146510057508942453519509 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G003082F03AtanDown * q11EdgeS003G003082F03AtanH0) + ((q11EdgeS003G003082F03AtanDown * q11EdgeS003G003082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G003082F03AtanUp - q11EdgeS003G003082F03AtanDown)) = N3.frac (251520710877970839547800621156937860435857777380235033081906897271074235138388207540478238592996211343049883461633234082146510057508942453519509) (((9009 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G003082F03AtanSeries.lo = N3.frac (251520710871726094001970682503261306015524108315750582066465430969264935071672935707132393804688047031124999250416390255594441126219007965154155) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e82439e55d66ec6a
  have hBridge52 : q11EdgeS003G003082F03AtanSeries.hi = N3.frac (251520710877970839547800621156937860435857777380235033081906897271074235138388207540478238592996211343049883461633234082146510057508942453519509) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e47e78fcebb76f01
  have hInt53 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (251520710871726094001970682503261306015524108315750582066465430969264935071672935707132393804688047031124999250416390255594441126219007965154155 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) = (251520710871726094001970682503261306015524108315750582066465430969264935071672935707132393804688047031124999250416390255594441126219007965154155 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G003082F03AtanDown * q11EdgeS003G003082F03AtanH0) - ((q11EdgeS003G003082F03AtanDown * q11EdgeS003G003082F03AtanP6) / (13 : Rat))) = q11EdgeS003G003082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (251520710877970839547800621156937860435857777380235033081906897271074235138388207540478238592996211343049883461633234082146510057508942453519509 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) = (251520710877970839547800621156937860435857777380235033081906897271074235138388207540478238592996211343049883461633234082146510057508942453519509 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G003082F03AtanDown * q11EdgeS003G003082F03AtanH0) + ((q11EdgeS003G003082F03AtanDown * q11EdgeS003G003082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G003082F03AtanUp - q11EdgeS003G003082F03AtanDown)) = q11EdgeS003G003082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_de7cd9c6db831672 : q11EdgeS003G003082F03AtanShifted.lo = N3.frac (251520710871726094001970682503261306015524108315750582066465430969264935071672935707132393804688047031124999250416390255594441126219007965154155) (((9009 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G003082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_49b0ecdd10bfd011 : q11EdgeS003G003082F03AtanShifted.hi = N3.frac (251520710877970839547800621156937860435857777380235033081906897271074235138388207540478238592996211343049883461633234082146510057508942453519509) (((9009 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G003082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082F03AtanShifted_exact : atanS q11EdgeS003G003082F03AtanReduced = q11EdgeS003G003082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G003082F03AtanReduced q11EdgeS003G003082F03AtanRatio q11EdgeS003G003082F03AtanIndex q11EdgeS003G003082F03AtanSeries q11EdgeS003G003082F03AtanShifted
    q11EdgeS003G003082F03AtanIndex_exact q11EdgeS003G003082F03AtanRatio_exact q11EdgeS003G003082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082F03AtanSeries.lo = N3.frac (251520710871726094001970682503261306015524108315750582066465430969264935071672935707132393804688047031124999250416390255594441126219007965154155) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e82439e55d66ec6a
  have hBridge5 : q11EdgeS003G003082F03AtanSeries.hi = N3.frac (251520710877970839547800621156937860435857777380235033081906897271074235138388207540478238592996211343049883461633234082146510057508942453519509) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e47e78fcebb76f01
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) + (251520710871726094001970682503261306015524108315750582066465430969264935071672935707132393804688047031124999250416390255594441126219007965154155 : Int) * 1) * (((9009 * 2 ^ 468 : Nat) : Int) : Int) = (251520710871726094001970682503261306015524108315750582066465430969264935071672935707132393804688047031124999250416390255594441126219007965154155 : Int) * 1 * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G003082F03AtanSeries.lo) = N3.frac (251520710871726094001970682503261306015524108315750582066465430969264935071672935707132393804688047031124999250416390255594441126219007965154155) (((9009 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) + (251520710877970839547800621156937860435857777380235033081906897271074235138388207540478238592996211343049883461633234082146510057508942453519509 : Int) * 1) * (((9009 * 2 ^ 468 : Nat) : Int) : Int) = (251520710877970839547800621156937860435857777380235033081906897271074235138388207540478238592996211343049883461633234082146510057508942453519509 : Int) * 1 * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G003082F03AtanSeries.hi) = N3.frac (251520710877970839547800621156937860435857777380235033081906897271074235138388207540478238592996211343049883461633234082146510057508942453519509) (((9009 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G003082F03AtanShifted.lo = N3.frac (251520710871726094001970682503261306015524108315750582066465430969264935071672935707132393804688047031124999250416390255594441126219007965154155) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_de7cd9c6db831672
  have hBridge17 : q11EdgeS003G003082F03AtanShifted.hi = N3.frac (251520710877970839547800621156937860435857777380235033081906897271074235138388207540478238592996211343049883461633234082146510057508942453519509) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_49b0ecdd10bfd011
  have hInt18 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (251520710871726094001970682503261306015524108315750582066465430969264935071672935707132393804688047031124999250416390255594441126219007965154155 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) = (251520710871726094001970682503261306015524108315750582066465430969264935071672935707132393804688047031124999250416390255594441126219007965154155 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G003082F03AtanSeries.lo) = q11EdgeS003G003082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (251520710877970839547800621156937860435857777380235033081906897271074235138388207540478238592996211343049883461633234082146510057508942453519509 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) = (251520710877970839547800621156937860435857777380235033081906897271074235138388207540478238592996211343049883461633234082146510057508942453519509 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G003082F03AtanSeries.hi) = q11EdgeS003G003082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G003082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_bbfa3dc6c6ee9c76 : q11EdgeS003G003082F03AtanPositive.lo = N3.frac (1004584698303855053885735197008638744260059375974691755304297667633609299412662794630053337040357839717931169101902803612945160710399688047651417581823723430267) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G003082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5d69c05de516a43f : q11EdgeS003G003082F03AtanPositive.hi = N3.frac (1004584698304450599232964276169814341648549263924333583906516990546669136564068114170714851083887510947818073324366042321490886467072069773574341676854447054469) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G003082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082F03AtanPositive_exact : atanP q11EdgeS003G003082F03AtanMagnitude = q11EdgeS003G003082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G003082F03AtanMagnitude q11EdgeS003G003082F03AtanReduced q11EdgeS003G003082F03AtanShifted q11EdgeS003G003082F03AtanPositive
    q11EdgeS003G003082F03AtanReduced_exact q11EdgeS003G003082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082F03AtanMagnitude = N3.frac (618399667210328520823) (22663279837500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (22663279837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22663279837499999999 rfl
  have hInt7 : (1 : Int) * 22663279837500000000 < (618399667210328520823 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 595736387372828520822 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G003082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G003082F03AtanShifted.lo = N3.frac (251520710871726094001970682503261306015524108315750582066465430969264935071672935707132393804688047031124999250416390255594441126219007965154155) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_de7cd9c6db831672
  have hBridge24 : q11EdgeS003G003082F03AtanShifted.hi = N3.frac (251520710877970839547800621156937860435857777380235033081906897271074235138388207540478238592996211343049883461633234082146510057508942453519509) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_49b0ecdd10bfd011
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) - (251520710877970839547800621156937860435857777380235033081906897271074235138388207540478238592996211343049883461633234082146510057508942453519509 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) = (1004584698303855053885735197008638744260059375974691755304297667633609299412662794630053337040357839717931169101902803612945160710399688047651417581823723430267 : Int) * 100000000000000000000 * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G003082F03AtanShifted.hi) = N3.frac (1004584698303855053885735197008638744260059375974691755304297667633609299412662794630053337040357839717931169101902803612945160710399688047651417581823723430267) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) - (251520710871726094001970682503261306015524108315750582066465430969264935071672935707132393804688047031124999250416390255594441126219007965154155 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) = (1004584698304450599232964276169814341648549263924333583906516990546669136564068114170714851083887510947818073324366042321490886467072069773574341676854447054469 : Int) * 200000000000000000000 * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G003082F03AtanShifted.lo) = N3.frac (1004584698304450599232964276169814341648549263924333583906516990546669136564068114170714851083887510947818073324366042321490886467072069773574341676854447054469) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G003082F03AtanPositive.lo = N3.frac (1004584698303855053885735197008638744260059375974691755304297667633609299412662794630053337040357839717931169101902803612945160710399688047651417581823723430267) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_bbfa3dc6c6ee9c76
  have hBridge46 : q11EdgeS003G003082F03AtanPositive.hi = N3.frac (1004584698304450599232964276169814341648549263924333583906516990546669136564068114170714851083887510947818073324366042321490886467072069773574341676854447054469) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5d69c05de516a43f
  have hInt47 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (1004584698303855053885735197008638744260059375974691755304297667633609299412662794630053337040357839717931169101902803612945160710399688047651417581823723430267 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) = (1004584698303855053885735197008638744260059375974691755304297667633609299412662794630053337040357839717931169101902803612945160710399688047651417581823723430267 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G003082F03AtanShifted.hi) = q11EdgeS003G003082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (1004584698304450599232964276169814341648549263924333583906516990546669136564068114170714851083887510947818073324366042321490886467072069773574341676854447054469 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) = (1004584698304450599232964276169814341648549263924333583906516990546669136564068114170714851083887510947818073324366042321490886467072069773574341676854447054469 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G003082F03AtanShifted.lo) = q11EdgeS003G003082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G003082F03AtanValue_exact : atanI q11EdgeS003G003082F03AtanArgument = q11EdgeS003G003082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G003082F03AtanArgument q11EdgeS003G003082F03AtanMagnitude q11EdgeS003G003082F03AtanPositive q11EdgeS003G003082F03AtanValue
    q11EdgeS003G003082F03AtanMagnitude_exact q11EdgeS003G003082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082F03AtanArgument = N3.frac (618399667210328520823) (22663279837500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (22663279837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22663279837499999999 rfl
  have hInt7 : (0 : Int) * 22663279837500000000 ≤ (618399667210328520823 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 618399667210328520823 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G003082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G003082F03AtanPositive.lo = N3.frac (1004584698303855053885735197008638744260059375974691755304297667633609299412662794630053337040357839717931169101902803612945160710399688047651417581823723430267) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_bbfa3dc6c6ee9c76
  have hBridge10 : q11EdgeS003G003082F03AtanPositive.hi = N3.frac (1004584698304450599232964276169814341648549263924333583906516990546669136564068114170714851083887510947818073324366042321490886467072069773574341676854447054469) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5d69c05de516a43f
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1686831649441 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) ≤ (1004584698303855053885735197008638744260059375974691755304297667633609299412662794630053337040357839717931169101902803612945160710399688047651417581823723430267 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 134769973122073355139865555908800408143141583414014144151115332800836480680574493456742855519881298859014563067492006875668346419854906258507819506099596296192 rfl
  have hInt13 : (1004584698303855053885735197008638744260059375974691755304297667633609299412662794630053337040357839717931169101902803612945160710399688047651417581823723430267 : Int) * 1099511627776 < ((1686831649441 : Int)+1) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 520039033595838892556020262617502876856053918429190696356479187641001453980785695667822662068148297354676392647593192824652976187364037331892180493900403703807 rfl
  have hBridge14 : (rdn q11EdgeS003G003082F03AtanPositive.lo) = N3.frac (1686831649441) 1099511627776 := root129_rdn_cert (1686831649441 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1686831649443 : Int)-1) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) < (1004584698304450599232964276169814341648549263924333583906516990546669136564068114170714851083887510947818073324366042321490886467072069773574341676854447054469 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 134770000550429067109721483770228469170480164174171845942516487590140400117376230170169872458917664671286824106369775621486748424986530309030464283618725330943 rfl
  have hInt17 : (1004584698304450599232964276169814341648549263924333583906516990546669136564068114170714851083887510947818073324366042321490886467072069773574341676854447054469 : Int) * 1099511627776 ≤ (1686831649443 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 520039006167483180586164334756074815828715337669032994565078032851697534543983958954395645129111931542404131608715424078834574182232413281369535716381274669056 rfl
  have hBridge18 : (rup q11EdgeS003G003082F03AtanPositive.hi) = N3.frac (1686831649443) 1099511627776 := root129_rup_cert (1686831649443 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G003082F03AtanValue.lo = N3.frac (1686831649441) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G003082F03AtanValue.hi = N3.frac (1686831649443) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1686831649441 : Int) * 1099511627776 = (1686831649441 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G003082F03AtanPositive.lo) = q11EdgeS003G003082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1686831649443 : Int) * 1099511627776 = (1686831649443 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G003082F03AtanPositive.hi) = q11EdgeS003G003082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G003082F03 : EV := ⟨⟨((2681573712721 : Rat) / 549755813888), ((2681573712725 : Rat) / 549755813888)⟩, ⟨((3898489824195 : Rat) / 2199023255552), ((3898489824197 : Rat) / 2199023255552)⟩, ⟨((1686831649441 : Rat) / 1099511627776), ((1686831649443 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G003082F03AtU_exact : edge q11EdgeS003G003082F03U q11EdgeS003G003082Y = q11EdgeS003G003082F03 := by
  refine q11Edge082_exact q11EdgeS003G003082F03U q11EdgeS003G003082Y q11EdgeS003G003082F03LogArgument q11EdgeS003G003082F03AtanArgument q11EdgeS003G003082F03LogValue q11EdgeS003G003082F03AtanValue q11EdgeS003G003082F03
    q11EdgeS003G003082F03LogArgument_exact q11EdgeS003G003082F03AtanArgument_exact q11EdgeS003G003082F03LogValue_exact q11EdgeS003G003082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082F03U = N3.frac (1855199001630985562469) (315320765905721405000) := rfl
  have hBridge5 : q11EdgeS003G003082Y = N3.frac (13597967902500000) (63064153181144281) := rfl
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
  have hInt17 : 0 < (315320765905721405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 315320765905721404999 rfl
  have hInt18 : (0 : Int) * 315320765905721405000 ≤ (1855199001630985562469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1855199001630985562469 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G003082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (63064153181144281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63064153181144280 rfl
  have hInt22 : (0 : Int) * 63064153181144281 ≤ (13597967902500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13597967902500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G003082F03LogValue.lo = N3.frac (3898489824195) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G003082F03LogValue.hi = N3.frac (3898489824197) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3898489824195 : Int) * (2199023255552 : Int) = (3898489824195 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082F03LogValue.lo) = N3.frac (3898489824195) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3898489824197 : Int) * (2199023255552 : Int) = (3898489824197 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082F03LogValue.hi) = N3.frac (3898489824197) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G003082F03AtanValue.lo = N3.frac (1686831649441) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G003082F03AtanValue.hi = N3.frac (1686831649443) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3898489824195 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1699466568643 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082F03LogValue.lo) - (1 : Rat)) = N3.frac (1699466568643) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (693397697185149569926231490560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1855199001630985562469 : Int) * (1699466568643 : Int) * (693397697185149569926231490560000 : Int) = (3152848681451730394355464753059567 : Int) * 315320765905721405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G003082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082F03LogValue.lo) - (1 : Rat))) = N3.frac (3152848681451730394355464753059567) (693397697185149569926231490560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (63064153181144281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2166867803703592406019473408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (13597967902500000 : Int) * (1686831649441 : Int) * (2166867803703592406019473408 : Int) = (716796332063120314609453125 : Int) * 63064153181144281 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G003082Y * q11EdgeS003G003082F03AtanValue.lo) = N3.frac (716796332063120314609453125) (2166867803703592406019473408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (693397697185149569926231490560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2166867803703592406019473408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (693397697185149569926231490560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((3152848681451730394355464753059567 : Int) * 2166867803703592406019473408 + (716796332063120314609453125 : Int) * 693397697185149569926231490560000) * (693397697185149569926231490560000 : Int) = (3382223507711928895030489753059567 : Int) * 693397697185149569926231490560000 * 2166867803703592406019473408 := rfl
  have hBridge57 : ((q11EdgeS003G003082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082F03AtanValue.lo)) = N3.frac (3382223507711928895030489753059567) (693397697185149569926231490560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3898489824197 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1699466568645 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082F03LogValue.hi) - (1 : Rat)) = N3.frac (1699466568645) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (138679539437029913985246298112000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1855199001630985562469 : Int) * (1699466568645 : Int) * (138679539437029913985246298112000 : Int) = (630569736291088158471745344836901 : Int) * 315320765905721405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G003082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082F03LogValue.hi) - (1 : Rat))) = N3.frac (630569736291088158471745344836901) (138679539437029913985246298112000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (63064153181144281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2166867803703592406019473408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (13597967902500000 : Int) * (1686831649443 : Int) * (2166867803703592406019473408 : Int) = (716796332063970187603359375 : Int) * 63064153181144281 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G003082Y * q11EdgeS003G003082F03AtanValue.hi) = N3.frac (716796332063970187603359375) (2166867803703592406019473408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (138679539437029913985246298112000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2166867803703592406019473408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (138679539437029913985246298112000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((630569736291088158471745344836901 : Int) * 2166867803703592406019473408 + (716796332063970187603359375 : Int) * 138679539437029913985246298112000) * (138679539437029913985246298112000 : Int) = (676444701543182250478360344836901 : Int) * 138679539437029913985246298112000 * 2166867803703592406019473408 := rfl
  have hBridge77 : ((q11EdgeS003G003082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082F03AtanValue.hi)) = N3.frac (676444701543182250478360344836901) (138679539437029913985246298112000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (693397697185149569926231490560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5363147425442 : Int) * 693397697185149569926231490560000 ≤ (3382223507711928895030489753059567 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 648982322180857078842661632212992 rfl
  have hInt80 : (3382223507711928895030489753059567 : Int) * 1099511627776 < ((5363147425442 : Int)+1) * 693397697185149569926231490560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44415375004292491083569858347007 rfl
  have hBridge81 : (rdn ((q11EdgeS003G003082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082F03AtanValue.lo))) = N3.frac (5363147425442) 1099511627776 := root129_rdn_cert (5363147425442 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (138679539437029913985246298112000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5363147425450 : Int)-1) * 138679539437029913985246298112000 < (676444701543182250478360344836901 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34769333321334325578946289074175 rfl
  have hInt84 : (676444701543182250478360344836901 : Int) * 1099511627776 ≤ (5363147425450 : Int) * 138679539437029913985246298112000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 103910206115695588406300009037824 rfl
  have hBridge85 : (rup ((q11EdgeS003G003082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082F03AtanValue.hi))) = N3.frac (5363147425450) 1099511627776 := root129_rup_cert (5363147425450 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G003082F03.g.lo = N3.frac (2681573712721) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5363147425442 : Int) * 549755813888 = (2681573712721 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G003082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082F03AtanValue.lo))) = q11EdgeS003G003082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G003082F03.g.hi = N3.frac (2681573712725) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5363147425450 : Int) * 549755813888 = (2681573712725 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G003082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082F03AtanValue.hi))) = q11EdgeS003G003082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G003082F03.l.lo = N3.frac (3898489824195) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3898489824195 : Int) * 2199023255552 = (3898489824195 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082F03LogValue.lo) = q11EdgeS003G003082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G003082F03.l.hi = N3.frac (3898489824197) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3898489824197 : Int) * 2199023255552 = (3898489824197 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082F03LogValue.hi) = q11EdgeS003G003082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G003082F03.a.lo = N3.frac (1686831649441) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1686831649441 : Int) * 1099511627776 = (1686831649441 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G003082F03AtanValue.lo = q11EdgeS003G003082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G003082F03.a.hi = N3.frac (1686831649443) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1686831649443 : Int) * 1099511627776 = (1686831649443 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G003082F03AtanValue.hi = q11EdgeS003G003082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G003082F03_exact : edge (q11EdgeS003G003082X + frequencyEdge 3) q11EdgeS003G003082Y = q11EdgeS003G003082F03 := by
  rw [q11EdgeS003G003082F03U_exact]
  exact q11EdgeS003G003082F03AtU_exact

end Li2Lean.P0.Q11Data
end
