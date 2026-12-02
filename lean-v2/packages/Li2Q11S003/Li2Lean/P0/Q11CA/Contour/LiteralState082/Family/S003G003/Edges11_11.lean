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
def q11EdgeS003G003082F02U : Rat := ((1539878235725264157469 : Rat) / 315320765905721405000)
def q11EdgeS003G003082F02LogArgument : Rat := ((2375847599137287713187915922539218428485961 : Rat) / 99427185411370758423280913475174025000000)
def q11EdgeS003G003082F02AtanArgument : Rat := ((1539878235725264157469 : Rat) / 67989839512500000000)
theorem q11EdgeS003G003082F02U_exact : q11EdgeS003G003082X + frequencyEdge 2 = q11EdgeS003G003082F02U := by
  have hBridge1 : q11EdgeS003G003082X = N3.frac (751576320960960644969) (315320765905721405000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751576320960960644969 : Int) * 2 + (5 : Int) * 315320765905721405000) * (315320765905721405000 : Int) = (1539878235725264157469 : Int) * 315320765905721405000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G003082X + frequencyEdge 2) = N3.frac (1539878235725264157469) (315320765905721405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G003082F02U = N3.frac (1539878235725264157469) (315320765905721405000) := rfl
  have hInt9 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1539878235725264157469 : Int) * 315320765905721405000 = (1539878235725264157469 : Int) * 315320765905721405000 := rfl
  have hBridge12 : (q11EdgeS003G003082X + frequencyEdge 2) = q11EdgeS003G003082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G003082F02LogArgument_exact : q11EdgeS003G003082F02U ^ 2 + q11EdgeS003G003082Y ^ 2 = q11EdgeS003G003082F02LogArgument := by
  have hBridge1 : q11EdgeS003G003082F02U = N3.frac (1539878235725264157469) (315320765905721405000) := rfl
  have hInt2 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1539878235725264157469 : Int) * (1539878235725264157469 : Int) * (99427185411370758423280913475174025000000 : Int) = (2371224980860352206950259672539218428485961 : Int) * 315320765905721405000 * 315320765905721405000 := rfl
  have hBridge6 : (q11EdgeS003G003082F02U * q11EdgeS003G003082F02U) = N3.frac (2371224980860352206950259672539218428485961) (99427185411370758423280913475174025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F02U ^ 2) = (q11EdgeS003G003082F02U * q11EdgeS003G003082F02U) := pow_two q11EdgeS003G003082F02U
  have hBridge8 : (q11EdgeS003G003082F02U ^ 2) = N3.frac (2371224980860352206950259672539218428485961) (99427185411370758423280913475174025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2371224980860352206950259672539218428485961 : Int) * 3977087416454830336931236539006961 + (184904731077420249506250000000000 : Int) * 99427185411370758423280913475174025000000) * (99427185411370758423280913475174025000000 : Int) = (2375847599137287713187915922539218428485961 : Int) * 99427185411370758423280913475174025000000 * 3977087416454830336931236539006961 := rfl
  have hBridge21 : ((q11EdgeS003G003082F02U ^ 2) + (q11EdgeS003G003082Y ^ 2)) = N3.frac (2375847599137287713187915922539218428485961) (99427185411370758423280913475174025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G003082F02LogArgument = N3.frac (2375847599137287713187915922539218428485961) (99427185411370758423280913475174025000000) := rfl
  have hInt23 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2375847599137287713187915922539218428485961 : Int) * 99427185411370758423280913475174025000000 = (2375847599137287713187915922539218428485961 : Int) * 99427185411370758423280913475174025000000 := rfl
  have hBridge26 : ((q11EdgeS003G003082F02U ^ 2) + (q11EdgeS003G003082Y ^ 2)) = q11EdgeS003G003082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G003082F02AtanArgument_exact : q11EdgeS003G003082F02U / q11EdgeS003G003082Y = q11EdgeS003G003082F02AtanArgument := by
  have hBridge1 : q11EdgeS003G003082F02U = N3.frac (1539878235725264157469) (315320765905721405000) := rfl
  have hBridge2 : q11EdgeS003G003082Y = N3.frac (13597967902500000) (63064153181144281) := rfl
  have hInt3 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (63064153181144281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (67989839512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13597967902500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1539878235725264157469 : Int) * 63064153181144281 * (67989839512500000000 : Int) = (1539878235725264157469 : Int) * 315320765905721405000 * (13597967902500000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G003082F02U / q11EdgeS003G003082Y) = N3.frac (1539878235725264157469) (67989839512500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G003082F02AtanArgument = N3.frac (1539878235725264157469) (67989839512500000000) := rfl
  have hInt10 : (67989839512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (67989839512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1539878235725264157469 : Int) * 67989839512500000000 = (1539878235725264157469 : Int) * 67989839512500000000 := rfl
  have hBridge13 : (q11EdgeS003G003082F02U / q11EdgeS003G003082Y) = q11EdgeS003G003082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G003082F02LogK : Int := 5
def q11EdgeS003G003082F02LogDown : Rat := ((51314877799 : Rat) / 68719476736)
def q11EdgeS003G003082F02LogUp : Rat := ((821038044785 : Rat) / 1099511627776)
def q11EdgeS003G003082F02LogY : Rat := ((-17404598937 : Rat) / 120034354535)
theorem q11EdgeS003G003082F02LogK_exact : logRed q11EdgeS003G003082F02LogArgument = q11EdgeS003G003082F02LogK := by
  have hBridge1 : q11EdgeS003G003082F02LogArgument = N3.frac (2375847599137287713187915922539218428485961) (99427185411370758423280913475174025000000) := rfl
  have hInt2 : (99427185411370758423280913475174025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (17589875586022106603657576441862800859641 : Int) * 2375847599137287713187915922539218428485961 + (-420316269713040664685307039314070912579556 : Int) * 99427185411370758423280913475174025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G003082F02LogArgument.num = (2375847599137287713187915922539218428485961 : Int) ∧ q11EdgeS003G003082F02LogArgument.den = (99427185411370758423280913475174025000000 : Nat) := N3.canonical hInt2 (17589875586022106603657576441862800859641) (-420316269713040664685307039314070912579556) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 2375847599137287713187915922539218428485961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2375847599137287713187915922539218428485961 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2375847599137287713187915922539218428485961 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 99427185411370758423280913475174025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (99427185411370758423280913475174025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 99427185411370758423280913475174025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1590834966581932134772494615602784400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2375847599137287713187915922539218428485961 : Int) * 1 * (1590834966581932134772494615602784400000000 : Int) = (2375847599137287713187915922539218428485961 : Int) * 99427185411370758423280913475174025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G003082F02LogArgument / pow2z (4 : Int)) = N3.frac (2375847599137287713187915922539218428485961) (1590834966581932134772494615602784400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1590834966581932134772494615602784400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1590834966581932134772494615602784399999999 rfl
  have hInt41 : (4 : Int) * 1590834966581932134772494615602784400000000 < (2375847599137287713187915922539218428485961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 764202931084134600473769305206517685457882 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G003082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (140 : Int) - 136 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G003082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G003082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2375847599137287713187915922539218428485961 : Int) - (Nat.log2 99427185411370758423280913475174025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G003082F02LogArgument (4) he hBridge42
theorem q11EdgeS003G003082F02LogDown_exact : rdn (q11EdgeS003G003082F02LogArgument / pow2z q11EdgeS003G003082F02LogK) = q11EdgeS003G003082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G003082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G003082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G003082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082F02LogArgument = N3.frac (2375847599137287713187915922539218428485961) (99427185411370758423280913475174025000000) := rfl
  have hInt10 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3181669933163864269544989231205568800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2375847599137287713187915922539218428485961 : Int) * 1 * (3181669933163864269544989231205568800000000 : Int) = (2375847599137287713187915922539218428485961 : Int) * 99427185411370758423280913475174025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082F02LogArgument / pow2z q11EdgeS003G003082F02LogK) = N3.frac (2375847599137287713187915922539218428485961) (3181669933163864269544989231205568800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3181669933163864269544989231205568800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (821038044784 : Int) * 3181669933163864269544989231205568800000000 ≤ (2375847599137287713187915922539218428485961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2241667875713742450769254778822487073652736 rfl
  have hInt18 : (2375847599137287713187915922539218428485961 : Int) * 1099511627776 < ((821038044784 : Int)+1) * 3181669933163864269544989231205568800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 940002057450121818775734452383081726347263 rfl
  have hBridge19 : (rdn (q11EdgeS003G003082F02LogArgument / pow2z q11EdgeS003G003082F02LogK)) = N3.frac (821038044784) 1099511627776 := root129_rdn_cert (821038044784 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G003082F02LogDown = N3.frac (51314877799) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (821038044784 : Int) * 68719476736 = (51314877799 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G003082F02LogArgument / pow2z q11EdgeS003G003082F02LogK)) = q11EdgeS003G003082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G003082F02LogUp_exact : rup (q11EdgeS003G003082F02LogArgument / pow2z q11EdgeS003G003082F02LogK) = q11EdgeS003G003082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G003082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G003082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G003082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082F02LogArgument = N3.frac (2375847599137287713187915922539218428485961) (99427185411370758423280913475174025000000) := rfl
  have hInt10 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3181669933163864269544989231205568800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2375847599137287713187915922539218428485961 : Int) * 1 * (3181669933163864269544989231205568800000000 : Int) = (2375847599137287713187915922539218428485961 : Int) * 99427185411370758423280913475174025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082F02LogArgument / pow2z q11EdgeS003G003082F02LogK) = N3.frac (2375847599137287713187915922539218428485961) (3181669933163864269544989231205568800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3181669933163864269544989231205568800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((821038044785 : Int)-1) * 3181669933163864269544989231205568800000000 < (2375847599137287713187915922539218428485961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2241667875713742450769254778822487073652735 rfl
  have hInt18 : (2375847599137287713187915922539218428485961 : Int) * 1099511627776 ≤ (821038044785 : Int) * 3181669933163864269544989231205568800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 940002057450121818775734452383081726347264 rfl
  have hBridge19 : (rup (q11EdgeS003G003082F02LogArgument / pow2z q11EdgeS003G003082F02LogK)) = N3.frac (821038044785) 1099511627776 := root129_rup_cert (821038044785 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G003082F02LogUp = N3.frac (821038044785) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (821038044785 : Int) * 1099511627776 = (821038044785 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G003082F02LogArgument / pow2z q11EdgeS003G003082F02LogK)) = q11EdgeS003G003082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G003082F02LogY_exact : logCoordinate q11EdgeS003G003082F02LogDown = q11EdgeS003G003082F02LogY := by
  have hBridge1 : q11EdgeS003G003082F02LogDown = N3.frac (51314877799) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((51314877799 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-17404598937 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS003G003082F02LogDown - (1 : Rat)) = N3.frac (-17404598937) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((51314877799 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (120034354535 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS003G003082F02LogDown + (1 : Rat)) = N3.frac (120034354535) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (120034354535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (120034354535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-17404598937 : Int) * 68719476736 * (120034354535 : Int) = (-17404598937 : Int) * 68719476736 * (120034354535 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G003082F02LogDown - (1 : Rat)) / (q11EdgeS003G003082F02LogDown + (1 : Rat))) = N3.frac (-17404598937) (120034354535) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G003082F02LogDown = ((q11EdgeS003G003082F02LogDown - (1 : Rat)) / (q11EdgeS003G003082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G003082F02LogDown = N3.frac (-17404598937) (120034354535) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G003082F02LogY = N3.frac (-17404598937) (120034354535) := rfl
  have hInt23 : (120034354535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (120034354535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-17404598937 : Int) * 120034354535 = (-17404598937 : Int) * 120034354535 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G003082F02LogDown = q11EdgeS003G003082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G003082F02LogH0 : Rat := ((4377491304842893556522708793095052577721553478030697566756797540767208819193607494167020253870866797576872051988 : Rat) / 4346639823308769926077155321009345151536028690031964006224733375151225627257666398993453940021876035329521484375)
def q11EdgeS003G003082F02LogH1 : Rat := ((305540819356719704634028672629258701800652338973871979034962879186219378560321568978120231 : Rat) / 905031689964479981741072407016126258324918829615160049138203557670645181310240375945703125)
def q11EdgeS003G003082F02LogH2 : Rat := ((4251494949447321750209446236161224887938045544710920345395934363808 : Rat) / 20937817438954663343104281279810876545006305406127389036608720984375)
def q11EdgeS003G003082F02LogH3 : Rat := ((211050601201116717069465794249284158459872357 : Rat) / 1453182923763254230662769285703457666950254375)
def q11EdgeS003G003082F02LogH4 : Rat := ((14656089957490474499836 : Rat) / 129674216417706675596025)
def q11EdgeS003G003082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G003082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G003082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G003082F02LogP1 : Rat := ((302920064157821529969 : Rat) / 14408246268634075066225)
def q11EdgeS003G003082F02LogP2 : Rat := ((91760565269378711942482431353755965140961 : Rat) / 207597560537607747237538469386208238135750625)
def q11EdgeS003G003082F02LogP3 : Rat := ((27796116318558169463487975369396472845034457434710695770960209 : Rat) / 2991116776993523334729183039972982363572329343732484148086960140625)
def q11EdgeS003G003082F02LogP4 : Rat := ((8420001338555910686193761254979651351624439212883340101293644785194814184600003521 : Rat) / 43096747141165713416241543191244107539281849029293335673247788460506913395725732187890625)
def q11EdgeS003G003082F02LogP5 : Rat := ((2550587345684299626232019849302372352575363726606298798086524191821613821403004815319781097967007020849 : Rat) / 620948546186967132296736474429906450219432670004566286603533339307317946751095199856207705717410862189931640625)
def q11EdgeS003G003082F02LogP6 : Rat := ((772624082394815763788846387874097207588036966871628335429164494150532592957301118865475208749798179515348137850153861323681 : Rat) / 8946779573612122804698934231927128555338784500214009177929051570918779243806173160954250524975831829250867471788888691057519775390625)
theorem q11EdgeS003G003082F02LogH6_exact : hsum (q11EdgeS003G003082F02LogY ^ 2) 6 0 = q11EdgeS003G003082F02LogH6 := by
  have hBridge1 : q11EdgeS003G003082F02LogY = N3.frac (-17404598937) (120034354535) := rfl
  have hInt2 : (120034354535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (120034354535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14408246268634075066225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17404598937 : Int) * (-17404598937 : Int) * (14408246268634075066225 : Int) = (302920064157821529969 : Int) * 120034354535 * 120034354535 := rfl
  have hBridge6 : (q11EdgeS003G003082F02LogY * q11EdgeS003G003082F02LogY) = N3.frac (302920064157821529969) (14408246268634075066225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F02LogY ^ 2) = (q11EdgeS003G003082F02LogY * q11EdgeS003G003082F02LogY) := pow_two q11EdgeS003G003082F02LogY
  have hBridge8 : (q11EdgeS003G003082F02LogY ^ 2) = N3.frac (302920064157821529969) (14408246268634075066225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G003082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G003082F02LogH5_exact : hsum (q11EdgeS003G003082F02LogY ^ 2) 5 1 = q11EdgeS003G003082F02LogH5 := by
  have hBridge1 : q11EdgeS003G003082F02LogY = N3.frac (-17404598937) (120034354535) := rfl
  have hInt2 : (120034354535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (120034354535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14408246268634075066225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17404598937 : Int) * (-17404598937 : Int) * (14408246268634075066225 : Int) = (302920064157821529969 : Int) * 120034354535 * 120034354535 := rfl
  have hBridge6 : (q11EdgeS003G003082F02LogY * q11EdgeS003G003082F02LogY) = N3.frac (302920064157821529969) (14408246268634075066225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F02LogY ^ 2) = (q11EdgeS003G003082F02LogY * q11EdgeS003G003082F02LogY) := pow_two q11EdgeS003G003082F02LogY
  have hBridge8 : (q11EdgeS003G003082F02LogY ^ 2) = N3.frac (302920064157821529969) (14408246268634075066225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (14408246268634075066225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (302920064157821529969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 14408246268634075066225 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G003082F02LogY ^ 2) * q11EdgeS003G003082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G003082F02LogY ^ 2) * q11EdgeS003G003082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G003082F02LogY ^ 2) * q11EdgeS003G003082F02LogH6)) = q11EdgeS003G003082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082F02LogY ^ 2) 5 0 q11EdgeS003G003082F02LogH6 q11EdgeS003G003082F02LogH5 q11EdgeS003G003082F02LogH6_exact hBridge32
theorem q11EdgeS003G003082F02LogH4_exact : hsum (q11EdgeS003G003082F02LogY ^ 2) 4 2 = q11EdgeS003G003082F02LogH4 := by
  have hBridge1 : q11EdgeS003G003082F02LogY = N3.frac (-17404598937) (120034354535) := rfl
  have hInt2 : (120034354535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (120034354535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14408246268634075066225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17404598937 : Int) * (-17404598937 : Int) * (14408246268634075066225 : Int) = (302920064157821529969 : Int) * 120034354535 * 120034354535 := rfl
  have hBridge6 : (q11EdgeS003G003082F02LogY * q11EdgeS003G003082F02LogY) = N3.frac (302920064157821529969) (14408246268634075066225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F02LogY ^ 2) = (q11EdgeS003G003082F02LogY * q11EdgeS003G003082F02LogY) := pow_two q11EdgeS003G003082F02LogY
  have hBridge8 : (q11EdgeS003G003082F02LogY ^ 2) = N3.frac (302920064157821529969) (14408246268634075066225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082F02LogH4 = N3.frac (14656089957490474499836) (129674216417706675596025) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (14408246268634075066225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14408246268634075066225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (302920064157821529969 : Int) * (1 : Int) * (14408246268634075066225 : Int) = (27538187650711048179 : Int) * 14408246268634075066225 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G003082F02LogY ^ 2) * q11EdgeS003G003082F02LogH5) = N3.frac (27538187650711048179) (14408246268634075066225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14408246268634075066225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (129674216417706675596025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14408246268634075066225 + (27538187650711048179 : Int) * 9) * (129674216417706675596025 : Int) = (14656089957490474499836 : Int) * 9 * 14408246268634075066225 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G003082F02LogY ^ 2) * q11EdgeS003G003082F02LogH5)) = N3.frac (14656089957490474499836) (129674216417706675596025) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (129674216417706675596025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (129674216417706675596025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14656089957490474499836 : Int) * 129674216417706675596025 = (14656089957490474499836 : Int) * 129674216417706675596025 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G003082F02LogY ^ 2) * q11EdgeS003G003082F02LogH5)) = q11EdgeS003G003082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082F02LogY ^ 2) 4 1 q11EdgeS003G003082F02LogH5 q11EdgeS003G003082F02LogH4 q11EdgeS003G003082F02LogH5_exact hBridge32
theorem q11EdgeS003G003082F02LogH3_exact : hsum (q11EdgeS003G003082F02LogY ^ 2) 3 3 = q11EdgeS003G003082F02LogH3 := by
  have hBridge1 : q11EdgeS003G003082F02LogY = N3.frac (-17404598937) (120034354535) := rfl
  have hInt2 : (120034354535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (120034354535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14408246268634075066225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17404598937 : Int) * (-17404598937 : Int) * (14408246268634075066225 : Int) = (302920064157821529969 : Int) * 120034354535 * 120034354535 := rfl
  have hBridge6 : (q11EdgeS003G003082F02LogY * q11EdgeS003G003082F02LogY) = N3.frac (302920064157821529969) (14408246268634075066225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F02LogY ^ 2) = (q11EdgeS003G003082F02LogY * q11EdgeS003G003082F02LogY) := pow_two q11EdgeS003G003082F02LogY
  have hBridge8 : (q11EdgeS003G003082F02LogY ^ 2) = N3.frac (302920064157821529969) (14408246268634075066225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082F02LogH3 = N3.frac (211050601201116717069465794249284158459872357) (1453182923763254230662769285703457666950254375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082F02LogH4 = N3.frac (14656089957490474499836) (129674216417706675596025) := rfl
  have hInt19 : (14408246268634075066225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (129674216417706675596025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (207597560537607747237538469386208238135750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (302920064157821529969 : Int) * (14656089957490474499836 : Int) * (207597560537607747237538469386208238135750625 : Int) = (493291523358424261703903551867988617731676 : Int) * 14408246268634075066225 * 129674216417706675596025 := rfl
  have hBridge23 : ((q11EdgeS003G003082F02LogY ^ 2) * q11EdgeS003G003082F02LogH4) = N3.frac (493291523358424261703903551867988617731676) (207597560537607747237538469386208238135750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (207597560537607747237538469386208238135750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1453182923763254230662769285703457666950254375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 207597560537607747237538469386208238135750625 + (493291523358424261703903551867988617731676 : Int) * 7) * (1453182923763254230662769285703457666950254375 : Int) = (211050601201116717069465794249284158459872357 : Int) * 7 * 207597560537607747237538469386208238135750625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G003082F02LogY ^ 2) * q11EdgeS003G003082F02LogH4)) = N3.frac (211050601201116717069465794249284158459872357) (1453182923763254230662769285703457666950254375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1453182923763254230662769285703457666950254375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1453182923763254230662769285703457666950254375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (211050601201116717069465794249284158459872357 : Int) * 1453182923763254230662769285703457666950254375 = (211050601201116717069465794249284158459872357 : Int) * 1453182923763254230662769285703457666950254375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G003082F02LogY ^ 2) * q11EdgeS003G003082F02LogH4)) = q11EdgeS003G003082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082F02LogY ^ 2) 3 2 q11EdgeS003G003082F02LogH4 q11EdgeS003G003082F02LogH3 q11EdgeS003G003082F02LogH4_exact hBridge32
theorem q11EdgeS003G003082F02LogH2_exact : hsum (q11EdgeS003G003082F02LogY ^ 2) 2 4 = q11EdgeS003G003082F02LogH2 := by
  have hBridge1 : q11EdgeS003G003082F02LogY = N3.frac (-17404598937) (120034354535) := rfl
  have hInt2 : (120034354535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (120034354535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14408246268634075066225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17404598937 : Int) * (-17404598937 : Int) * (14408246268634075066225 : Int) = (302920064157821529969 : Int) * 120034354535 * 120034354535 := rfl
  have hBridge6 : (q11EdgeS003G003082F02LogY * q11EdgeS003G003082F02LogY) = N3.frac (302920064157821529969) (14408246268634075066225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F02LogY ^ 2) = (q11EdgeS003G003082F02LogY * q11EdgeS003G003082F02LogY) := pow_two q11EdgeS003G003082F02LogY
  have hBridge8 : (q11EdgeS003G003082F02LogY ^ 2) = N3.frac (302920064157821529969) (14408246268634075066225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082F02LogH2 = N3.frac (4251494949447321750209446236161224887938045544710920345395934363808) (20937817438954663343104281279810876545006305406127389036608720984375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082F02LogH3 = N3.frac (211050601201116717069465794249284158459872357) (1453182923763254230662769285703457666950254375) := rfl
  have hInt19 : (14408246268634075066225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1453182923763254230662769285703457666950254375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20937817438954663343104281279810876545006305406127389036608720984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (302920064157821529969 : Int) * (211050601201116717069465794249284158459872357 : Int) * (20937817438954663343104281279810876545006305406127389036608720984375 : Int) = (63931461656389081588589980199049578936784463485442538074190166933 : Int) * 14408246268634075066225 * 1453182923763254230662769285703457666950254375 := rfl
  have hBridge23 : ((q11EdgeS003G003082F02LogY ^ 2) * q11EdgeS003G003082F02LogH3) = N3.frac (63931461656389081588589980199049578936784463485442538074190166933) (20937817438954663343104281279810876545006305406127389036608720984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20937817438954663343104281279810876545006305406127389036608720984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20937817438954663343104281279810876545006305406127389036608720984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 20937817438954663343104281279810876545006305406127389036608720984375 + (63931461656389081588589980199049578936784463485442538074190166933 : Int) * 5) * (20937817438954663343104281279810876545006305406127389036608720984375 : Int) = (4251494949447321750209446236161224887938045544710920345395934363808 : Int) * 5 * 20937817438954663343104281279810876545006305406127389036608720984375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G003082F02LogY ^ 2) * q11EdgeS003G003082F02LogH3)) = N3.frac (4251494949447321750209446236161224887938045544710920345395934363808) (20937817438954663343104281279810876545006305406127389036608720984375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20937817438954663343104281279810876545006305406127389036608720984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20937817438954663343104281279810876545006305406127389036608720984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4251494949447321750209446236161224887938045544710920345395934363808 : Int) * 20937817438954663343104281279810876545006305406127389036608720984375 = (4251494949447321750209446236161224887938045544710920345395934363808 : Int) * 20937817438954663343104281279810876545006305406127389036608720984375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G003082F02LogY ^ 2) * q11EdgeS003G003082F02LogH3)) = q11EdgeS003G003082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082F02LogY ^ 2) 2 3 q11EdgeS003G003082F02LogH3 q11EdgeS003G003082F02LogH2 q11EdgeS003G003082F02LogH3_exact hBridge32
theorem q11EdgeS003G003082F02LogH1_exact : hsum (q11EdgeS003G003082F02LogY ^ 2) 1 5 = q11EdgeS003G003082F02LogH1 := by
  have hBridge1 : q11EdgeS003G003082F02LogY = N3.frac (-17404598937) (120034354535) := rfl
  have hInt2 : (120034354535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (120034354535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14408246268634075066225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17404598937 : Int) * (-17404598937 : Int) * (14408246268634075066225 : Int) = (302920064157821529969 : Int) * 120034354535 * 120034354535 := rfl
  have hBridge6 : (q11EdgeS003G003082F02LogY * q11EdgeS003G003082F02LogY) = N3.frac (302920064157821529969) (14408246268634075066225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F02LogY ^ 2) = (q11EdgeS003G003082F02LogY * q11EdgeS003G003082F02LogY) := pow_two q11EdgeS003G003082F02LogY
  have hBridge8 : (q11EdgeS003G003082F02LogY ^ 2) = N3.frac (302920064157821529969) (14408246268634075066225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082F02LogH1 = N3.frac (305540819356719704634028672629258701800652338973871979034962879186219378560321568978120231) (905031689964479981741072407016126258324918829615160049138203557670645181310240375945703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082F02LogH2 = N3.frac (4251494949447321750209446236161224887938045544710920345395934363808) (20937817438954663343104281279810876545006305406127389036608720984375) := rfl
  have hInt19 : (14408246268634075066225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20937817438954663343104281279810876545006305406127389036608720984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (301677229988159993913690802338708752774972943205053349712734519223548393770080125315234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (302920064157821529969 : Int) * (4251494949447321750209446236161224887938045544710920345395934363808 : Int) * (301677229988159993913690802338708752774972943205053349712734519223548393770080125315234375 : Int) = (1287863122853236906779290096849983008559798589606209774076119987556994930080481220961952 : Int) * 14408246268634075066225 * 20937817438954663343104281279810876545006305406127389036608720984375 := rfl
  have hBridge23 : ((q11EdgeS003G003082F02LogY ^ 2) * q11EdgeS003G003082F02LogH2) = N3.frac (1287863122853236906779290096849983008559798589606209774076119987556994930080481220961952) (301677229988159993913690802338708752774972943205053349712734519223548393770080125315234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (301677229988159993913690802338708752774972943205053349712734519223548393770080125315234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (905031689964479981741072407016126258324918829615160049138203557670645181310240375945703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 301677229988159993913690802338708752774972943205053349712734519223548393770080125315234375 + (1287863122853236906779290096849983008559798589606209774076119987556994930080481220961952 : Int) * 3) * (905031689964479981741072407016126258324918829615160049138203557670645181310240375945703125 : Int) = (305540819356719704634028672629258701800652338973871979034962879186219378560321568978120231 : Int) * 3 * 301677229988159993913690802338708752774972943205053349712734519223548393770080125315234375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G003082F02LogY ^ 2) * q11EdgeS003G003082F02LogH2)) = N3.frac (305540819356719704634028672629258701800652338973871979034962879186219378560321568978120231) (905031689964479981741072407016126258324918829615160049138203557670645181310240375945703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (905031689964479981741072407016126258324918829615160049138203557670645181310240375945703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (905031689964479981741072407016126258324918829615160049138203557670645181310240375945703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (305540819356719704634028672629258701800652338973871979034962879186219378560321568978120231 : Int) * 905031689964479981741072407016126258324918829615160049138203557670645181310240375945703125 = (305540819356719704634028672629258701800652338973871979034962879186219378560321568978120231 : Int) * 905031689964479981741072407016126258324918829615160049138203557670645181310240375945703125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G003082F02LogY ^ 2) * q11EdgeS003G003082F02LogH2)) = q11EdgeS003G003082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082F02LogY ^ 2) 1 4 q11EdgeS003G003082F02LogH2 q11EdgeS003G003082F02LogH1 q11EdgeS003G003082F02LogH2_exact hBridge32
theorem q11EdgeS003G003082F02LogH0_exact : hsum (q11EdgeS003G003082F02LogY ^ 2) 0 6 = q11EdgeS003G003082F02LogH0 := by
  have hBridge1 : q11EdgeS003G003082F02LogY = N3.frac (-17404598937) (120034354535) := rfl
  have hInt2 : (120034354535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (120034354535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14408246268634075066225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17404598937 : Int) * (-17404598937 : Int) * (14408246268634075066225 : Int) = (302920064157821529969 : Int) * 120034354535 * 120034354535 := rfl
  have hBridge6 : (q11EdgeS003G003082F02LogY * q11EdgeS003G003082F02LogY) = N3.frac (302920064157821529969) (14408246268634075066225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F02LogY ^ 2) = (q11EdgeS003G003082F02LogY * q11EdgeS003G003082F02LogY) := pow_two q11EdgeS003G003082F02LogY
  have hBridge8 : (q11EdgeS003G003082F02LogY ^ 2) = N3.frac (302920064157821529969) (14408246268634075066225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082F02LogH0 = N3.frac (4377491304842893556522708793095052577721553478030697566756797540767208819193607494167020253870866797576872051988) (4346639823308769926077155321009345151536028690031964006224733375151225627257666398993453940021876035329521484375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082F02LogH1 = N3.frac (305540819356719704634028672629258701800652338973871979034962879186219378560321568978120231) (905031689964479981741072407016126258324918829615160049138203557670645181310240375945703125) := rfl
  have hInt19 : (14408246268634075066225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (905031689964479981741072407016126258324918829615160049138203557670645181310240375945703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4346639823308769926077155321009345151536028690031964006224733375151225627257666398993453940021876035329521484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (302920064157821529969 : Int) * (305540819356719704634028672629258701800652338973871979034962879186219378560321568978120231 : Int) * (4346639823308769926077155321009345151536028690031964006224733375151225627257666398993453940021876035329521484375 : Int) = (30851481534123630445553472085707426185524787998733560532064165615983191935941095173566313848990762247350567613 : Int) * 14408246268634075066225 * 905031689964479981741072407016126258324918829615160049138203557670645181310240375945703125 := rfl
  have hBridge23 : ((q11EdgeS003G003082F02LogY ^ 2) * q11EdgeS003G003082F02LogH1) = N3.frac (30851481534123630445553472085707426185524787998733560532064165615983191935941095173566313848990762247350567613) (4346639823308769926077155321009345151536028690031964006224733375151225627257666398993453940021876035329521484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4346639823308769926077155321009345151536028690031964006224733375151225627257666398993453940021876035329521484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4346639823308769926077155321009345151536028690031964006224733375151225627257666398993453940021876035329521484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4346639823308769926077155321009345151536028690031964006224733375151225627257666398993453940021876035329521484375 + (30851481534123630445553472085707426185524787998733560532064165615983191935941095173566313848990762247350567613 : Int) * 1) * (4346639823308769926077155321009345151536028690031964006224733375151225627257666398993453940021876035329521484375 : Int) = (4377491304842893556522708793095052577721553478030697566756797540767208819193607494167020253870866797576872051988 : Int) * 1 * 4346639823308769926077155321009345151536028690031964006224733375151225627257666398993453940021876035329521484375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G003082F02LogY ^ 2) * q11EdgeS003G003082F02LogH1)) = N3.frac (4377491304842893556522708793095052577721553478030697566756797540767208819193607494167020253870866797576872051988) (4346639823308769926077155321009345151536028690031964006224733375151225627257666398993453940021876035329521484375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4346639823308769926077155321009345151536028690031964006224733375151225627257666398993453940021876035329521484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4346639823308769926077155321009345151536028690031964006224733375151225627257666398993453940021876035329521484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4377491304842893556522708793095052577721553478030697566756797540767208819193607494167020253870866797576872051988 : Int) * 4346639823308769926077155321009345151536028690031964006224733375151225627257666398993453940021876035329521484375 = (4377491304842893556522708793095052577721553478030697566756797540767208819193607494167020253870866797576872051988 : Int) * 4346639823308769926077155321009345151536028690031964006224733375151225627257666398993453940021876035329521484375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G003082F02LogY ^ 2) * q11EdgeS003G003082F02LogH1)) = q11EdgeS003G003082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082F02LogY ^ 2) 0 5 q11EdgeS003G003082F02LogH1 q11EdgeS003G003082F02LogH0 q11EdgeS003G003082F02LogH1_exact hBridge32
theorem q11EdgeS003G003082F02LogP0_exact : (q11EdgeS003G003082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G003082F02LogP0 := by
  have hBridge1 : q11EdgeS003G003082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G003082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G003082F02LogP1_exact : (q11EdgeS003G003082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G003082F02LogP1 := by
  have hBridge1 : q11EdgeS003G003082F02LogP1 = N3.frac (302920064157821529969) (14408246268634075066225) := rfl
  have hBridge2 : q11EdgeS003G003082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G003082F02LogY = N3.frac (-17404598937) (120034354535) := rfl
  have hInt4 : (120034354535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (120034354535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14408246268634075066225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17404598937 : Int) * (-17404598937 : Int) * (14408246268634075066225 : Int) = (302920064157821529969 : Int) * 120034354535 * 120034354535 := rfl
  have hBridge8 : (q11EdgeS003G003082F02LogY * q11EdgeS003G003082F02LogY) = N3.frac (302920064157821529969) (14408246268634075066225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082F02LogY ^ 2) = (q11EdgeS003G003082F02LogY * q11EdgeS003G003082F02LogY) := pow_two q11EdgeS003G003082F02LogY
  have hBridge10 : (q11EdgeS003G003082F02LogY ^ 2) = N3.frac (302920064157821529969) (14408246268634075066225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14408246268634075066225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14408246268634075066225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (302920064157821529969 : Int) * (14408246268634075066225 : Int) = (302920064157821529969 : Int) * 1 * 14408246268634075066225 := rfl
  have hBridge15 : (q11EdgeS003G003082F02LogP0 * (q11EdgeS003G003082F02LogY ^ 2)) = N3.frac (302920064157821529969) (14408246268634075066225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14408246268634075066225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14408246268634075066225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (302920064157821529969 : Int) * 14408246268634075066225 = (302920064157821529969 : Int) * 14408246268634075066225 := rfl
  have hBridge19 : (q11EdgeS003G003082F02LogP0 * (q11EdgeS003G003082F02LogY ^ 2)) = q11EdgeS003G003082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082F02LogY ^ 2) 0 q11EdgeS003G003082F02LogP0 q11EdgeS003G003082F02LogP1 q11EdgeS003G003082F02LogP0_exact hBridge19
theorem q11EdgeS003G003082F02LogP2_exact : (q11EdgeS003G003082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G003082F02LogP2 := by
  have hBridge1 : q11EdgeS003G003082F02LogP2 = N3.frac (91760565269378711942482431353755965140961) (207597560537607747237538469386208238135750625) := rfl
  have hBridge2 : q11EdgeS003G003082F02LogP1 = N3.frac (302920064157821529969) (14408246268634075066225) := rfl
  have hBridge3 : q11EdgeS003G003082F02LogY = N3.frac (-17404598937) (120034354535) := rfl
  have hInt4 : (120034354535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (120034354535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14408246268634075066225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17404598937 : Int) * (-17404598937 : Int) * (14408246268634075066225 : Int) = (302920064157821529969 : Int) * 120034354535 * 120034354535 := rfl
  have hBridge8 : (q11EdgeS003G003082F02LogY * q11EdgeS003G003082F02LogY) = N3.frac (302920064157821529969) (14408246268634075066225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082F02LogY ^ 2) = (q11EdgeS003G003082F02LogY * q11EdgeS003G003082F02LogY) := pow_two q11EdgeS003G003082F02LogY
  have hBridge10 : (q11EdgeS003G003082F02LogY ^ 2) = N3.frac (302920064157821529969) (14408246268634075066225) := hBridge9.trans hBridge8
  have hInt11 : (14408246268634075066225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14408246268634075066225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (207597560537607747237538469386208238135750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (302920064157821529969 : Int) * (302920064157821529969 : Int) * (207597560537607747237538469386208238135750625 : Int) = (91760565269378711942482431353755965140961 : Int) * 14408246268634075066225 * 14408246268634075066225 := rfl
  have hBridge15 : (q11EdgeS003G003082F02LogP1 * (q11EdgeS003G003082F02LogY ^ 2)) = N3.frac (91760565269378711942482431353755965140961) (207597560537607747237538469386208238135750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (207597560537607747237538469386208238135750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (207597560537607747237538469386208238135750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (91760565269378711942482431353755965140961 : Int) * 207597560537607747237538469386208238135750625 = (91760565269378711942482431353755965140961 : Int) * 207597560537607747237538469386208238135750625 := rfl
  have hBridge19 : (q11EdgeS003G003082F02LogP1 * (q11EdgeS003G003082F02LogY ^ 2)) = q11EdgeS003G003082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082F02LogY ^ 2) 1 q11EdgeS003G003082F02LogP1 q11EdgeS003G003082F02LogP2 q11EdgeS003G003082F02LogP1_exact hBridge19
theorem q11EdgeS003G003082F02LogP3_exact : (q11EdgeS003G003082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G003082F02LogP3 := by
  have hBridge1 : q11EdgeS003G003082F02LogP3 = N3.frac (27796116318558169463487975369396472845034457434710695770960209) (2991116776993523334729183039972982363572329343732484148086960140625) := rfl
  have hBridge2 : q11EdgeS003G003082F02LogP2 = N3.frac (91760565269378711942482431353755965140961) (207597560537607747237538469386208238135750625) := rfl
  have hBridge3 : q11EdgeS003G003082F02LogY = N3.frac (-17404598937) (120034354535) := rfl
  have hInt4 : (120034354535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (120034354535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14408246268634075066225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17404598937 : Int) * (-17404598937 : Int) * (14408246268634075066225 : Int) = (302920064157821529969 : Int) * 120034354535 * 120034354535 := rfl
  have hBridge8 : (q11EdgeS003G003082F02LogY * q11EdgeS003G003082F02LogY) = N3.frac (302920064157821529969) (14408246268634075066225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082F02LogY ^ 2) = (q11EdgeS003G003082F02LogY * q11EdgeS003G003082F02LogY) := pow_two q11EdgeS003G003082F02LogY
  have hBridge10 : (q11EdgeS003G003082F02LogY ^ 2) = N3.frac (302920064157821529969) (14408246268634075066225) := hBridge9.trans hBridge8
  have hInt11 : (207597560537607747237538469386208238135750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14408246268634075066225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2991116776993523334729183039972982363572329343732484148086960140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91760565269378711942482431353755965140961 : Int) * (302920064157821529969 : Int) * (2991116776993523334729183039972982363572329343732484148086960140625 : Int) = (27796116318558169463487975369396472845034457434710695770960209 : Int) * 207597560537607747237538469386208238135750625 * 14408246268634075066225 := rfl
  have hBridge15 : (q11EdgeS003G003082F02LogP2 * (q11EdgeS003G003082F02LogY ^ 2)) = N3.frac (27796116318558169463487975369396472845034457434710695770960209) (2991116776993523334729183039972982363572329343732484148086960140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2991116776993523334729183039972982363572329343732484148086960140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2991116776993523334729183039972982363572329343732484148086960140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27796116318558169463487975369396472845034457434710695770960209 : Int) * 2991116776993523334729183039972982363572329343732484148086960140625 = (27796116318558169463487975369396472845034457434710695770960209 : Int) * 2991116776993523334729183039972982363572329343732484148086960140625 := rfl
  have hBridge19 : (q11EdgeS003G003082F02LogP2 * (q11EdgeS003G003082F02LogY ^ 2)) = q11EdgeS003G003082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082F02LogY ^ 2) 2 q11EdgeS003G003082F02LogP2 q11EdgeS003G003082F02LogP3 q11EdgeS003G003082F02LogP2_exact hBridge19
theorem q11EdgeS003G003082F02LogP4_exact : (q11EdgeS003G003082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G003082F02LogP4 := by
  have hBridge1 : q11EdgeS003G003082F02LogP4 = N3.frac (8420001338555910686193761254979651351624439212883340101293644785194814184600003521) (43096747141165713416241543191244107539281849029293335673247788460506913395725732187890625) := rfl
  have hBridge2 : q11EdgeS003G003082F02LogP3 = N3.frac (27796116318558169463487975369396472845034457434710695770960209) (2991116776993523334729183039972982363572329343732484148086960140625) := rfl
  have hBridge3 : q11EdgeS003G003082F02LogY = N3.frac (-17404598937) (120034354535) := rfl
  have hInt4 : (120034354535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (120034354535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14408246268634075066225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17404598937 : Int) * (-17404598937 : Int) * (14408246268634075066225 : Int) = (302920064157821529969 : Int) * 120034354535 * 120034354535 := rfl
  have hBridge8 : (q11EdgeS003G003082F02LogY * q11EdgeS003G003082F02LogY) = N3.frac (302920064157821529969) (14408246268634075066225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082F02LogY ^ 2) = (q11EdgeS003G003082F02LogY * q11EdgeS003G003082F02LogY) := pow_two q11EdgeS003G003082F02LogY
  have hBridge10 : (q11EdgeS003G003082F02LogY ^ 2) = N3.frac (302920064157821529969) (14408246268634075066225) := hBridge9.trans hBridge8
  have hInt11 : (2991116776993523334729183039972982363572329343732484148086960140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14408246268634075066225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (43096747141165713416241543191244107539281849029293335673247788460506913395725732187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27796116318558169463487975369396472845034457434710695770960209 : Int) * (302920064157821529969 : Int) * (43096747141165713416241543191244107539281849029293335673247788460506913395725732187890625 : Int) = (8420001338555910686193761254979651351624439212883340101293644785194814184600003521 : Int) * 2991116776993523334729183039972982363572329343732484148086960140625 * 14408246268634075066225 := rfl
  have hBridge15 : (q11EdgeS003G003082F02LogP3 * (q11EdgeS003G003082F02LogY ^ 2)) = N3.frac (8420001338555910686193761254979651351624439212883340101293644785194814184600003521) (43096747141165713416241543191244107539281849029293335673247788460506913395725732187890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (43096747141165713416241543191244107539281849029293335673247788460506913395725732187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (43096747141165713416241543191244107539281849029293335673247788460506913395725732187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8420001338555910686193761254979651351624439212883340101293644785194814184600003521 : Int) * 43096747141165713416241543191244107539281849029293335673247788460506913395725732187890625 = (8420001338555910686193761254979651351624439212883340101293644785194814184600003521 : Int) * 43096747141165713416241543191244107539281849029293335673247788460506913395725732187890625 := rfl
  have hBridge19 : (q11EdgeS003G003082F02LogP3 * (q11EdgeS003G003082F02LogY ^ 2)) = q11EdgeS003G003082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082F02LogY ^ 2) 3 q11EdgeS003G003082F02LogP3 q11EdgeS003G003082F02LogP4 q11EdgeS003G003082F02LogP3_exact hBridge19
theorem q11EdgeS003G003082F02LogP5_exact : (q11EdgeS003G003082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G003082F02LogP5 := by
  have hBridge1 : q11EdgeS003G003082F02LogP5 = N3.frac (2550587345684299626232019849302372352575363726606298798086524191821613821403004815319781097967007020849) (620948546186967132296736474429906450219432670004566286603533339307317946751095199856207705717410862189931640625) := rfl
  have hBridge2 : q11EdgeS003G003082F02LogP4 = N3.frac (8420001338555910686193761254979651351624439212883340101293644785194814184600003521) (43096747141165713416241543191244107539281849029293335673247788460506913395725732187890625) := rfl
  have hBridge3 : q11EdgeS003G003082F02LogY = N3.frac (-17404598937) (120034354535) := rfl
  have hInt4 : (120034354535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (120034354535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14408246268634075066225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17404598937 : Int) * (-17404598937 : Int) * (14408246268634075066225 : Int) = (302920064157821529969 : Int) * 120034354535 * 120034354535 := rfl
  have hBridge8 : (q11EdgeS003G003082F02LogY * q11EdgeS003G003082F02LogY) = N3.frac (302920064157821529969) (14408246268634075066225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082F02LogY ^ 2) = (q11EdgeS003G003082F02LogY * q11EdgeS003G003082F02LogY) := pow_two q11EdgeS003G003082F02LogY
  have hBridge10 : (q11EdgeS003G003082F02LogY ^ 2) = N3.frac (302920064157821529969) (14408246268634075066225) := hBridge9.trans hBridge8
  have hInt11 : (43096747141165713416241543191244107539281849029293335673247788460506913395725732187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14408246268634075066225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (620948546186967132296736474429906450219432670004566286603533339307317946751095199856207705717410862189931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8420001338555910686193761254979651351624439212883340101293644785194814184600003521 : Int) * (302920064157821529969 : Int) * (620948546186967132296736474429906450219432670004566286603533339307317946751095199856207705717410862189931640625 : Int) = (2550587345684299626232019849302372352575363726606298798086524191821613821403004815319781097967007020849 : Int) * 43096747141165713416241543191244107539281849029293335673247788460506913395725732187890625 * 14408246268634075066225 := rfl
  have hBridge15 : (q11EdgeS003G003082F02LogP4 * (q11EdgeS003G003082F02LogY ^ 2)) = N3.frac (2550587345684299626232019849302372352575363726606298798086524191821613821403004815319781097967007020849) (620948546186967132296736474429906450219432670004566286603533339307317946751095199856207705717410862189931640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (620948546186967132296736474429906450219432670004566286603533339307317946751095199856207705717410862189931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (620948546186967132296736474429906450219432670004566286603533339307317946751095199856207705717410862189931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2550587345684299626232019849302372352575363726606298798086524191821613821403004815319781097967007020849 : Int) * 620948546186967132296736474429906450219432670004566286603533339307317946751095199856207705717410862189931640625 = (2550587345684299626232019849302372352575363726606298798086524191821613821403004815319781097967007020849 : Int) * 620948546186967132296736474429906450219432670004566286603533339307317946751095199856207705717410862189931640625 := rfl
  have hBridge19 : (q11EdgeS003G003082F02LogP4 * (q11EdgeS003G003082F02LogY ^ 2)) = q11EdgeS003G003082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082F02LogY ^ 2) 4 q11EdgeS003G003082F02LogP4 q11EdgeS003G003082F02LogP5 q11EdgeS003G003082F02LogP4_exact hBridge19
theorem q11EdgeS003G003082F02LogP6_exact : (q11EdgeS003G003082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G003082F02LogP6 := by
  have hBridge1 : q11EdgeS003G003082F02LogP6 = N3.frac (772624082394815763788846387874097207588036966871628335429164494150532592957301118865475208749798179515348137850153861323681) (8946779573612122804698934231927128555338784500214009177929051570918779243806173160954250524975831829250867471788888691057519775390625) := rfl
  have hBridge2 : q11EdgeS003G003082F02LogP5 = N3.frac (2550587345684299626232019849302372352575363726606298798086524191821613821403004815319781097967007020849) (620948546186967132296736474429906450219432670004566286603533339307317946751095199856207705717410862189931640625) := rfl
  have hBridge3 : q11EdgeS003G003082F02LogY = N3.frac (-17404598937) (120034354535) := rfl
  have hInt4 : (120034354535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (120034354535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14408246268634075066225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17404598937 : Int) * (-17404598937 : Int) * (14408246268634075066225 : Int) = (302920064157821529969 : Int) * 120034354535 * 120034354535 := rfl
  have hBridge8 : (q11EdgeS003G003082F02LogY * q11EdgeS003G003082F02LogY) = N3.frac (302920064157821529969) (14408246268634075066225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082F02LogY ^ 2) = (q11EdgeS003G003082F02LogY * q11EdgeS003G003082F02LogY) := pow_two q11EdgeS003G003082F02LogY
  have hBridge10 : (q11EdgeS003G003082F02LogY ^ 2) = N3.frac (302920064157821529969) (14408246268634075066225) := hBridge9.trans hBridge8
  have hInt11 : (620948546186967132296736474429906450219432670004566286603533339307317946751095199856207705717410862189931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14408246268634075066225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8946779573612122804698934231927128555338784500214009177929051570918779243806173160954250524975831829250867471788888691057519775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2550587345684299626232019849302372352575363726606298798086524191821613821403004815319781097967007020849 : Int) * (302920064157821529969 : Int) * (8946779573612122804698934231927128555338784500214009177929051570918779243806173160954250524975831829250867471788888691057519775390625 : Int) = (772624082394815763788846387874097207588036966871628335429164494150532592957301118865475208749798179515348137850153861323681 : Int) * 620948546186967132296736474429906450219432670004566286603533339307317946751095199856207705717410862189931640625 * 14408246268634075066225 := rfl
  have hBridge15 : (q11EdgeS003G003082F02LogP5 * (q11EdgeS003G003082F02LogY ^ 2)) = N3.frac (772624082394815763788846387874097207588036966871628335429164494150532592957301118865475208749798179515348137850153861323681) (8946779573612122804698934231927128555338784500214009177929051570918779243806173160954250524975831829250867471788888691057519775390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8946779573612122804698934231927128555338784500214009177929051570918779243806173160954250524975831829250867471788888691057519775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8946779573612122804698934231927128555338784500214009177929051570918779243806173160954250524975831829250867471788888691057519775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (772624082394815763788846387874097207588036966871628335429164494150532592957301118865475208749798179515348137850153861323681 : Int) * 8946779573612122804698934231927128555338784500214009177929051570918779243806173160954250524975831829250867471788888691057519775390625 = (772624082394815763788846387874097207588036966871628335429164494150532592957301118865475208749798179515348137850153861323681 : Int) * 8946779573612122804698934231927128555338784500214009177929051570918779243806173160954250524975831829250867471788888691057519775390625 := rfl
  have hBridge19 : (q11EdgeS003G003082F02LogP5 * (q11EdgeS003G003082F02LogY ^ 2)) = q11EdgeS003G003082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082F02LogY ^ 2) 5 q11EdgeS003G003082F02LogP5 q11EdgeS003G003082F02LogP6 q11EdgeS003G003082F02LogP5_exact hBridge19
def q11EdgeS003G003082F02LogPositive : QI := ⟨((872375605675 : Rat) / 274877906944), ((3489502422759 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G003082F02LogPositive_exact : logPos q11EdgeS003G003082F02LogArgument q11EdgeS003G003082F02LogK = q11EdgeS003G003082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G003082F02LogArgument q11EdgeS003G003082F02LogK q11EdgeS003G003082F02LogDown q11EdgeS003G003082F02LogUp q11EdgeS003G003082F02LogY q11EdgeS003G003082F02LogH0 q11EdgeS003G003082F02LogP6 q11EdgeS003G003082F02LogPositive
    q11EdgeS003G003082F02LogDown_exact q11EdgeS003G003082F02LogUp_exact q11EdgeS003G003082F02LogY_exact q11EdgeS003G003082F02LogH0_exact q11EdgeS003G003082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082F02LogDown = N3.frac (51314877799) (68719476736) := rfl
  have hBridge5 : q11EdgeS003G003082F02LogUp = N3.frac (821038044785) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G003082F02LogY = N3.frac (-17404598937) (120034354535) := rfl
  have hBridge7 : q11EdgeS003G003082F02LogH0 = N3.frac (4377491304842893556522708793095052577721553478030697566756797540767208819193607494167020253870866797576872051988) (4346639823308769926077155321009345151536028690031964006224733375151225627257666398993453940021876035329521484375) := rfl
  have hBridge8 : q11EdgeS003G003082F02LogP6 = N3.frac (772624082394815763788846387874097207588036966871628335429164494150532592957301118865475208749798179515348137850153861323681) (8946779573612122804698934231927128555338784500214009177929051570918779243806173160954250524975831829250867471788888691057519775390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (51314877799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51314877798 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G003082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (120034354535 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 120034354534 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-17404598937 : Int) * 1 < (0 : Int) * 120034354535 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17404598936 rfl
  have hBridge16 : q11EdgeS003G003082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G003082F02LogY) = N3.frac (17404598937) (120034354535) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-17404598937) (120034354535))
  have hInt18 : (120034354535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4346639823308769926077155321009345151536028690031964006224733375151225627257666398993453940021876035329521484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (521746105586994646081491003566297469967658967605228388005538592838749376182024488333537017380778493680563967407368212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-17404598937 : Int) * (4377491304842893556522708793095052577721553478030697566756797540767208819193607494167020253870866797576872051988 : Int) * (521746105586994646081491003566297469967658967605228388005538592838749376182024488333537017380778493680563967407368212890625 : Int) = (-76188480510995368145859286876662705034171659545721731723743845015561176778994086190174554410978358400375021491815353536756 : Int) * 120034354535 * 4346639823308769926077155321009345151536028690031964006224733375151225627257666398993453940021876035329521484375 := rfl
  have hBridge22 : (q11EdgeS003G003082F02LogY * q11EdgeS003G003082F02LogH0) = N3.frac (-76188480510995368145859286876662705034171659545721731723743845015561176778994086190174554410978358400375021491815353536756) (521746105586994646081491003566297469967658967605228388005538592838749376182024488333537017380778493680563967407368212890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (521746105586994646081491003566297469967658967605228388005538592838749376182024488333537017380778493680563967407368212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (521746105586994646081491003566297469967658967605228388005538592838749376182024488333537017380778493680563967407368212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-76188480510995368145859286876662705034171659545721731723743845015561176778994086190174554410978358400375021491815353536756 : Int) * (521746105586994646081491003566297469967658967605228388005538592838749376182024488333537017380778493680563967407368212890625 : Int) = (-152376961021990736291718573753325410068343319091443463447487690031122353557988172380349108821956716800750042983630707073512 : Int) * 1 * 521746105586994646081491003566297469967658967605228388005538592838749376182024488333537017380778493680563967407368212890625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G003082F02LogY * q11EdgeS003G003082F02LogH0)) = N3.frac (-152376961021990736291718573753325410068343319091443463447487690031122353557988172380349108821956716800750042983630707073512) (521746105586994646081491003566297469967658967605228388005538592838749376182024488333537017380778493680563967407368212890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (120034354535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8946779573612122804698934231927128555338784500214009177929051570918779243806173160954250524975831829250867471788888691057519775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1073920911285453679313190435531788865296058025734651161037279673339963443440429392023584126430158870098836209565006575816050412797011849365234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17404598937 : Int) * (772624082394815763788846387874097207588036966871628335429164494150532592957301118865475208749798179515348137850153861323681 : Int) * (1073920911285453679313190435531788865296058025734651161037279673339963443440429392023584126430158870098836209565006575816050412797011849365234375 : Int) = (13447212283149410856750198934849801949021416527530646742269515793690502285368496739794960464206590494157363375211717360080583745527097 : Int) * 120034354535 * 8946779573612122804698934231927128555338784500214009177929051570918779243806173160954250524975831829250867471788888691057519775390625 := rfl
  have hBridge32 : ((-q11EdgeS003G003082F02LogY) * q11EdgeS003G003082F02LogP6) = N3.frac (13447212283149410856750198934849801949021416527530646742269515793690502285368496739794960464206590494157363375211717360080583745527097) (1073920911285453679313190435531788865296058025734651161037279673339963443440429392023584126430158870098836209565006575816050412797011849365234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (120034354535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (120034354535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (14408246268634075066225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-17404598937 : Int) * (-17404598937 : Int) * (14408246268634075066225 : Int) = (302920064157821529969 : Int) * 120034354535 * 120034354535 := rfl
  have hBridge37 : (q11EdgeS003G003082F02LogY * q11EdgeS003G003082F02LogY) = N3.frac (302920064157821529969) (14408246268634075066225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G003082F02LogY ^ 2) = (q11EdgeS003G003082F02LogY * q11EdgeS003G003082F02LogY) := pow_two q11EdgeS003G003082F02LogY
  have hBridge39 : (q11EdgeS003G003082F02LogY ^ 2) = N3.frac (302920064157821529969) (14408246268634075066225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (14408246268634075066225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (14408246268634075066225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 14408246268634075066225 - (302920064157821529969 : Int) * 1) * (14408246268634075066225 : Int) = (14105326204476253536256 : Int) * 1 * 14408246268634075066225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G003082F02LogY ^ 2)) = N3.frac (14105326204476253536256) (14408246268634075066225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1073920911285453679313190435531788865296058025734651161037279673339963443440429392023584126430158870098836209565006575816050412797011849365234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14408246268634075066225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1051342716459952830113509075833371774055888935101505521430717568326264933171757148150276452253590621965711718209564904899565091133849600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (14105326204476253536256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (13447212283149410856750198934849801949021416527530646742269515793690502285368496739794960464206590494157363375211717360080583745527097 : Int) * 14408246268634075066225 * (1051342716459952830113509075833371774055888935101505521430717568326264933171757148150276452253590621965711718209564904899565091133849600000000000 : Int) = (13447212283149410856750198934849801949021416527530646742269515793690502285368496739794960464206590494157363375211717360080583745527097 : Int) * 1073920911285453679313190435531788865296058025734651161037279673339963443440429392023584126430158870098836209565006575816050412797011849365234375 * (14105326204476253536256 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G003082F02LogY) * q11EdgeS003G003082F02LogP6) / ((1 : Rat) - (q11EdgeS003G003082F02LogY ^ 2))) = N3.frac (13447212283149410856750198934849801949021416527530646742269515793690502285368496739794960464206590494157363375211717360080583745527097) (1051342716459952830113509075833371774055888935101505521430717568326264933171757148150276452253590621965711718209564904899565091133849600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1051342716459952830113509075833371774055888935101505521430717568326264933171757148150276452253590621965711718209564904899565091133849600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (525671358229976415056754537916685887027944467550752760715358784163132466585878574075138226126795310982855859104782452449782545566924800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (13447212283149410856750198934849801949021416527530646742269515793690502285368496739794960464206590494157363375211717360080583745527097 : Int) * (525671358229976415056754537916685887027944467550752760715358784163132466585878574075138226126795310982855859104782452449782545566924800000000000 : Int) = (13447212283149410856750198934849801949021416527530646742269515793690502285368496739794960464206590494157363375211717360080583745527097 : Int) * 1 * 1051342716459952830113509075833371774055888935101505521430717568326264933171757148150276452253590621965711718209564904899565091133849600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G003082F02LogY) * q11EdgeS003G003082F02LogP6) / ((1 : Rat) - (q11EdgeS003G003082F02LogY ^ 2)))) = N3.frac (13447212283149410856750198934849801949021416527530646742269515793690502285368496739794960464206590494157363375211717360080583745527097) (525671358229976415056754537916685887027944467550752760715358784163132466585878574075138226126795310982855859104782452449782545566924800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS003G003082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G003082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G003082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G003082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((821038044785 : Int) * 68719476736 - (51314877799 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge71 : (q11EdgeS003G003082F02LogUp - q11EdgeS003G003082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (821038044784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (51314877799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 68719476736 * (821038044784 : Int) = (1 : Int) * 1099511627776 * (51314877799 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G003082F02LogUp - q11EdgeS003G003082F02LogDown) / q11EdgeS003G003082F02LogDown) = N3.frac (1) (821038044784) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (521746105586994646081491003566297469967658967605228388005538592838749376182024488333537017380778493680563967407368212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (525671358229976415056754537916685887027944467550752760715358784163132466585878574075138226126795310982855859104782452449782545566924800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (735939901521966981079456353083360241839122254571053865001502297828385453220230003705193516577513435375998202746695433429695563793694720000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-152376961021990736291718573753325410068343319091443463447487690031122353557988172380349108821956716800750042983630707073512 : Int) * 525671358229976415056754537916685887027944467550752760715358784163132466585878574075138226126795310982855859104782452449782545566924800000000000 - (13447212283149410856750198934849801949021416527530646742269515793690502285368496739794960464206590494157363375211717360080583745527097 : Int) * 521746105586994646081491003566297469967658967605228388005538592838749376182024488333537017380778493680563967407368212890625) * (735939901521966981079456353083360241839122254571053865001502297828385453220230003705193516577513435375998202746695433429695563793694720000000000 : Int) = (-214932674145020359135558930249059445062152365011972060089256549305355521961966105297236766434468686666259394774306437772011913631532593538663043 : Int) * 521746105586994646081491003566297469967658967605228388005538592838749376182024488333537017380778493680563967407368212890625 * 525671358229976415056754537916685887027944467550752760715358784163132466585878574075138226126795310982855859104782452449782545566924800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G003082F02LogY * q11EdgeS003G003082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G003082F02LogY) * q11EdgeS003G003082F02LogP6) / ((1 : Rat) - (q11EdgeS003G003082F02LogY ^ 2))))) = N3.frac (-214932674145020359135558930249059445062152365011972060089256549305355521961966105297236766434468686666259394774306437772011913631532593538663043) (735939901521966981079456353083360241839122254571053865001502297828385453220230003705193516577513435375998202746695433429695563793694720000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G003082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (735939901521966981079456353083360241839122254571053865001502297828385453220230003705193516577513435375998202746695433429695563793694720000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (7186913100800458799604065948079689861710178267295447900405295877230326691603808629933530435327279642343732448698197592086870740172800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-214932674145020359135558930249059445062152365011972060089256549305355521961966105297236766434468686666259394774306437772011913631532593538663043 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 735939901521966981079456353083360241839122254571053865001502297828385453220230003705193516577513435375998202746695433429695563793694720000000000) * (7186913100800458799604065948079689861710178267295447900405295877230326691603808629933530435327279642343732448698197592086870740172800000000000000000000 : Int) = (22808990867798395753479543528613141593353695509739108599000005014269255263065571519977566042563700776347245820320647159106596646574945616490705260939413 : Int) * 735939901521966981079456353083360241839122254571053865001502297828385453220230003705193516577513435375998202746695433429695563793694720000000000 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G003082F02LogY * q11EdgeS003G003082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G003082F02LogY) * q11EdgeS003G003082F02LogP6) / ((1 : Rat) - (q11EdgeS003G003082F02LogY ^ 2))))) + ((q11EdgeS003G003082F02LogK : Rat) * L2.lo)) = N3.frac (22808990867798395753479543528613141593353695509739108599000005014269255263065571519977566042563700776347245820320647159106596646574945616490705260939413) (7186913100800458799604065948079689861710178267295447900405295877230326691603808629933530435327279642343732448698197592086870740172800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (521746105586994646081491003566297469967658967605228388005538592838749376182024488333537017380778493680563967407368212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (525671358229976415056754537916685887027944467550752760715358784163132466585878574075138226126795310982855859104782452449782545566924800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (3679699507609834905397281765416801209195611272855269325007511489141927266101150018525967582887567176879991013733477167148477818968473600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-152376961021990736291718573753325410068343319091443463447487690031122353557988172380349108821956716800750042983630707073512 : Int) * 525671358229976415056754537916685887027944467550752760715358784163132466585878574075138226126795310982855859104782452449782545566924800000000000 + (13447212283149410856750198934849801949021416527530646742269515793690502285368496739794960464206590494157363375211717360080583745527097 : Int) * 521746105586994646081491003566297469967658967605228388005538592838749376182024488333537017380778493680563967407368212890625) * (3679699507609834905397281765416801209195611272855269325007511489141927266101150018525967582887567176879991013733477167148477818968473600000000000 : Int) = (-1074663370536840823713702899250794440222864597773560469060853692135004388698163494491024877815213986832404706953329101607095525116534795255935857 : Int) * 521746105586994646081491003566297469967658967605228388005538592838749376182024488333537017380778493680563967407368212890625 * 525671358229976415056754537916685887027944467550752760715358784163132466585878574075138226126795310982855859104782452449782545566924800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G003082F02LogY * q11EdgeS003G003082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G003082F02LogY) * q11EdgeS003G003082F02LogP6) / ((1 : Rat) - (q11EdgeS003G003082F02LogY ^ 2))))) = N3.frac (-1074663370536840823713702899250794440222864597773560469060853692135004388698163494491024877815213986832404706953329101607095525116534795255935857) (3679699507609834905397281765416801209195611272855269325007511489141927266101150018525967582887567176879991013733477167148477818968473600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3679699507609834905397281765416801209195611272855269325007511489141927266101150018525967582887567176879991013733477167148477818968473600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (821038044784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (3679699507609834905397281765416801209195611272855269325007511489141927266101150018525967582887567176879991013733477167148477818968473600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1074663370536840823713702899250794440222864597773560469060853692135004388698163494491024877815213986832404706953329101607095525116534795255935857 : Int) * 821038044784 + (1 : Int) * 3679699507609834905397281765416801209195611272855269325007511489141927266101150018525967582887567176879991013733477167148477818968473600000000000) * (3679699507609834905397281765416801209195611272855269325007511489141927266101150018525967582887567176879991013733477167148477818968473600000000000 : Int) = (-1074663370532359058793079889475100243400393663770923194173762533404815214851946917746540484774286636773093052534572771785394212348944395255935857 : Int) * 3679699507609834905397281765416801209195611272855269325007511489141927266101150018525967582887567176879991013733477167148477818968473600000000000 * 821038044784 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G003082F02LogY * q11EdgeS003G003082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G003082F02LogY) * q11EdgeS003G003082F02LogP6) / ((1 : Rat) - (q11EdgeS003G003082F02LogY ^ 2))))) + ((q11EdgeS003G003082F02LogUp - q11EdgeS003G003082F02LogDown) / q11EdgeS003G003082F02LogDown)) = N3.frac (-1074663370532359058793079889475100243400393663770923194173762533404815214851946917746540484774286636773093052534572771785394212348944395255935857) (3679699507609834905397281765416801209195611272855269325007511489141927266101150018525967582887567176879991013733477167148477818968473600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G003082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3679699507609834905397281765416801209195611272855269325007511489141927266101150018525967582887567176879991013733477167148477818968473600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (7186913100800458799604065948079689861710178267295447900405295877230326691603808629933530435327279642343732448698197592086870740172800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1074663370532359058793079889475100243400393663770923194173762533404815214851946917746540484774286636773093052534572771785394212348944395255935857 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 3679699507609834905397281765416801209195611272855269325007511489141927266101150018525967582887567176879991013733477167148477818968473600000000000) * (7186913100800458799604065948079689861710178267295447900405295877230326691603808629933530435327279642343732448698197592086870740172800000000000000000000 : Int) = (22808990868174846411493436613199559867645403654496962333997071946859565305219714422683333588908549500274655506358532418792271081882340066242896173234027 : Int) * 3679699507609834905397281765416801209195611272855269325007511489141927266101150018525967582887567176879991013733477167148477818968473600000000000 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G003082F02LogY * q11EdgeS003G003082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G003082F02LogY) * q11EdgeS003G003082F02LogP6) / ((1 : Rat) - (q11EdgeS003G003082F02LogY ^ 2))))) + ((q11EdgeS003G003082F02LogUp - q11EdgeS003G003082F02LogDown) / q11EdgeS003G003082F02LogDown)) + ((q11EdgeS003G003082F02LogK : Rat) * L2.hi)) = N3.frac (22808990868174846411493436613199559867645403654496962333997071946859565305219714422683333588908549500274655506358532418792271081882340066242896173234027) (7186913100800458799604065948079689861710178267295447900405295877230326691603808629933530435327279642343732448698197592086870740172800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (7186913100800458799604065948079689861710178267295447900405295877230326691603808629933530435327279642343732448698197592086870740172800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3489502422700 : Int) * 7186913100800458799604065948079689861710178267295447900405295877230326691603808629933530435327279642343732448698197592086870740172800000000000000000000 ≤ (22808990867798395753479543528613141593353695509739108599000005014269255263065571519977566042563700776347245820320647159106596646574945616490705260939413 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3362645819816994468231959991196983841955731627826083565804205180515671054057948423029161413311285422203217460602344080353613323811170229740818543935488 rfl
  have hInt115 : (22808990867798395753479543528613141593353695509739108599000005014269255263065571519977566042563700776347245820320647159106596646574945616490705260939413 : Int) * 1099511627776 < ((3489502422700 : Int)+1) * 7186913100800458799604065948079689861710178267295447900405295877230326691603808629933530435327279642343732448698197592086870740172800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3824267280983464331372105956882706019754446639469364334601090696714655637545860206904369022015994220140514988095853511733257416361629770259181456064511 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G003082F02LogY * q11EdgeS003G003082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G003082F02LogY) * q11EdgeS003G003082F02LogP6) / ((1 : Rat) - (q11EdgeS003G003082F02LogY ^ 2))))) + ((q11EdgeS003G003082F02LogK : Rat) * L2.lo))) = N3.frac (3489502422700) 1099511627776 := root129_rdn_cert (3489502422700 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (7186913100800458799604065948079689861710178267295447900405295877230326691603808629933530435327279642343732448698197592086870740172800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3489502422759 : Int)-1) * 7186913100800458799604065948079689861710178267295447900405295877230326691603808629933530435327279642343732448698197592086870740172800000000000000000000 < (22808990868174846411493436613199559867645403654496962333997071946859565305219714422683333588908549500274655506358532418792271081882340066242896173234027 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 433561743592268747638547510643847564990193651436506980292102874577563397173117551982535642231729725011057317819252212537988770128040029106308961533951 rfl
  have hInt119 : (22808990868174846411493436613199559867645403654496962333997071946859565305219714422683333588908549500274655506358532418792271081882340066242896173234027 : Int) * 1099511627776 ≤ (3489502422759 : Int) * 7186913100800458799604065948079689861710178267295447900405295877230326691603808629933530435327279642343732448698197592086870740172800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6753351357208190051965518437435842296719984615858940920113193002652763294430691077950994793095549917332675130878945379548881970044759970893691038466048 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G003082F02LogY * q11EdgeS003G003082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G003082F02LogY) * q11EdgeS003G003082F02LogP6) / ((1 : Rat) - (q11EdgeS003G003082F02LogY ^ 2))))) + ((q11EdgeS003G003082F02LogUp - q11EdgeS003G003082F02LogDown) / q11EdgeS003G003082F02LogDown)) + ((q11EdgeS003G003082F02LogK : Rat) * L2.hi))) = N3.frac (3489502422759) 1099511627776 := root129_rup_cert (3489502422759 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G003082F02LogPositive.lo = N3.frac (872375605675) (274877906944) := rfl
  have hBridge122 : q11EdgeS003G003082F02LogPositive.hi = N3.frac (3489502422759) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3489502422700 : Int) * 274877906944 = (872375605675 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G003082F02LogY * q11EdgeS003G003082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G003082F02LogY) * q11EdgeS003G003082F02LogP6) / ((1 : Rat) - (q11EdgeS003G003082F02LogY ^ 2))))) + ((q11EdgeS003G003082F02LogK : Rat) * L2.lo))) = q11EdgeS003G003082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3489502422759 : Int) * 1099511627776 = (3489502422759 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G003082F02LogY * q11EdgeS003G003082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G003082F02LogY) * q11EdgeS003G003082F02LogP6) / ((1 : Rat) - (q11EdgeS003G003082F02LogY ^ 2))))) + ((q11EdgeS003G003082F02LogUp - q11EdgeS003G003082F02LogDown) / q11EdgeS003G003082F02LogDown)) + ((q11EdgeS003G003082F02LogK : Rat) * L2.hi))) = q11EdgeS003G003082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G003082F02LogValue : QI := ⟨((872375605675 : Rat) / 274877906944), ((3489502422759 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G003082F02LogValue_exact : logI q11EdgeS003G003082F02LogArgument = q11EdgeS003G003082F02LogValue := by
  refine q11LogI082_exact q11EdgeS003G003082F02LogArgument q11EdgeS003G003082F02LogK q11EdgeS003G003082F02LogPositive q11EdgeS003G003082F02LogValue q11EdgeS003G003082F02LogK_exact q11EdgeS003G003082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082F02LogArgument = N3.frac (2375847599137287713187915922539218428485961) (99427185411370758423280913475174025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (99427185411370758423280913475174025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99427185411370758423280913475174024999999 rfl
  have hInt7 : (0 : Int) * 99427185411370758423280913475174025000000 < (2375847599137287713187915922539218428485961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2375847599137287713187915922539218428485960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G003082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G003082F02LogPositive.lo = N3.frac (872375605675) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G003082F02LogPositive.hi = N3.frac (3489502422759) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G003082F02LogValue.lo = N3.frac (872375605675) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G003082F02LogValue.hi = N3.frac (3489502422759) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (872375605675 : Int) * 274877906944 = (872375605675 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G003082F02LogPositive.lo = q11EdgeS003G003082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3489502422759 : Int) * 1099511627776 = (3489502422759 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G003082F02LogPositive.hi = q11EdgeS003G003082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G003082F02AtanMagnitude : Rat := ((1539878235725264157469 : Rat) / 67989839512500000000)
def q11EdgeS003G003082F02AtanReduced : Rat := ((67989839512500000000 : Rat) / 1539878235725264157469)
def q11EdgeS003G003082F02AtanRatio : Rat := ((67989839512500000000 : Rat) / 1539878235725264157469)
def q11EdgeS003G003082F02AtanDown : Rat := ((48546448271 : Rat) / 1099511627776)
def q11EdgeS003G003082F02AtanUp : Rat := ((3034153017 : Rat) / 68719476736)
def q11EdgeS003G003082F02AtanIndex : Nat := 0
theorem q11EdgeS003G003082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G003082F02AtanArgument = q11EdgeS003G003082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G003082F02AtanArgument = N3.frac (1539878235725264157469) (67989839512500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (67989839512500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67989839512499999999 rfl
  have hInt5 : (0 : Int) * 67989839512500000000 ≤ (1539878235725264157469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1539878235725264157469 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G003082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G003082F02AtanMagnitude = N3.frac (1539878235725264157469) (67989839512500000000) := rfl
  have hInt8 : (67989839512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (67989839512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1539878235725264157469 : Int) * 67989839512500000000 = (1539878235725264157469 : Int) * 67989839512500000000 := rfl
  have hBridge11 : q11EdgeS003G003082F02AtanArgument = q11EdgeS003G003082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G003082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G003082F02AtanMagnitude = q11EdgeS003G003082F02AtanReduced := by
  have hBridge1 : q11EdgeS003G003082F02AtanMagnitude = N3.frac (1539878235725264157469) (67989839512500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (67989839512500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67989839512499999999 rfl
  have hInt5 : (1 : Int) * 67989839512500000000 < (1539878235725264157469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1471888396212764157468 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G003082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (67989839512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1539878235725264157469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1539878235725264157469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 67989839512500000000 * (1539878235725264157469 : Int) = (67989839512500000000 : Int) * 1 * (1539878235725264157469 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G003082F02AtanMagnitude) = N3.frac (67989839512500000000) (1539878235725264157469) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G003082F02AtanReduced = N3.frac (67989839512500000000) (1539878235725264157469) := rfl
  have hInt14 : (1539878235725264157469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1539878235725264157469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (67989839512500000000 : Int) * 1539878235725264157469 = (67989839512500000000 : Int) * 1539878235725264157469 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G003082F02AtanMagnitude) = q11EdgeS003G003082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G003082F02AtanIndex_exact : atIdx q11EdgeS003G003082F02AtanReduced = q11EdgeS003G003082F02AtanIndex := by
  have hBridge1 : q11EdgeS003G003082F02AtanReduced = N3.frac (67989839512500000000) (1539878235725264157469) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1539878235725264157469 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1539878235725264157468 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (67989839512500000000 : Int) * 8 < (1 : Int) * 1539878235725264157469 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 995959519625264157468 rfl
  have hBridge13 : q11EdgeS003G003082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G003082F02AtanIndex]
theorem q11EdgeS003G003082F02AtanRatio_exact : (q11EdgeS003G003082F02AtanReduced - (q11EdgeS003G003082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G003082F02AtanReduced * ((q11EdgeS003G003082F02AtanIndex : Rat) / 4)) = q11EdgeS003G003082F02AtanRatio := by
  have hBridge1 : q11EdgeS003G003082F02AtanReduced = N3.frac (67989839512500000000) (1539878235725264157469) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G003082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G003082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G003082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G003082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1539878235725264157469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1539878235725264157469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((67989839512500000000 : Int) * 1 - (0 : Int) * 1539878235725264157469) * (1539878235725264157469 : Int) = (67989839512500000000 : Int) * 1539878235725264157469 * 1 := rfl
  have hBridge16 : (q11EdgeS003G003082F02AtanReduced - ((q11EdgeS003G003082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (67989839512500000000) (1539878235725264157469) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1539878235725264157469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (67989839512500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1539878235725264157469 * 1 := rfl
  have hBridge22 : (q11EdgeS003G003082F02AtanReduced * ((q11EdgeS003G003082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G003082F02AtanReduced * ((q11EdgeS003G003082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1539878235725264157469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1539878235725264157469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (67989839512500000000 : Int) * 1 * (1539878235725264157469 : Int) = (67989839512500000000 : Int) * 1539878235725264157469 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G003082F02AtanReduced - ((q11EdgeS003G003082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G003082F02AtanReduced * ((q11EdgeS003G003082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (67989839512500000000) (1539878235725264157469) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G003082F02AtanRatio = N3.frac (67989839512500000000) (1539878235725264157469) := rfl
  have hInt35 : (1539878235725264157469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1539878235725264157469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (67989839512500000000 : Int) * 1539878235725264157469 = (67989839512500000000 : Int) * 1539878235725264157469 := rfl
  have hBridge38 : ((q11EdgeS003G003082F02AtanReduced - ((q11EdgeS003G003082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G003082F02AtanReduced * ((q11EdgeS003G003082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G003082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G003082F02AtanDown_exact : rdn q11EdgeS003G003082F02AtanRatio = q11EdgeS003G003082F02AtanDown := by
  have hBridge1 : q11EdgeS003G003082F02AtanRatio = N3.frac (67989839512500000000) (1539878235725264157469) := rfl
  have hInt2 : 0 < (1539878235725264157469 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (48546448271 : Int) * 1539878235725264157469 ≤ (67989839512500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 342596710820793213901 rfl
  have hInt4 : (67989839512500000000 : Int) * 1099511627776 < ((48546448271 : Int)+1) * 1539878235725264157469 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1197281524904470943567 rfl
  have hBridge5 : (rdn q11EdgeS003G003082F02AtanRatio) = N3.frac (48546448271) 1099511627776 := root129_rdn_cert (48546448271 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G003082F02AtanDown = N3.frac (48546448271) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (48546448271 : Int) * 1099511627776 = (48546448271 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G003082F02AtanRatio) = q11EdgeS003G003082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G003082F02AtanUp_exact : rup q11EdgeS003G003082F02AtanRatio = q11EdgeS003G003082F02AtanUp := by
  have hBridge1 : q11EdgeS003G003082F02AtanRatio = N3.frac (67989839512500000000) (1539878235725264157469) := rfl
  have hInt2 : 0 < (1539878235725264157469 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((48546448272 : Int)-1) * 1539878235725264157469 < (67989839512500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 342596710820793213900 rfl
  have hInt4 : (67989839512500000000 : Int) * 1099511627776 ≤ (48546448272 : Int) * 1539878235725264157469 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1197281524904470943568 rfl
  have hBridge5 : (rup q11EdgeS003G003082F02AtanRatio) = N3.frac (48546448272) 1099511627776 := root129_rup_cert (48546448272 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G003082F02AtanUp = N3.frac (3034153017) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (48546448272 : Int) * 68719476736 = (3034153017 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G003082F02AtanRatio) = q11EdgeS003G003082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G003082F02AtanH0 : Rat := ((8941688344598517700027236213486983850987089793169608820028965557858123133598353228074517635677821261025211239633518656464293 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G003082F02AtanH1 : Rat := ((2464183365621191011067200423407602066334696627947903062969470408017193153274436645969795098921051067 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G003082F02AtanH2 : Rat := ((1222722616395820833198821540450752171497852636308528081233818797344550168293 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G003082F02AtanH3 : Rat := ((144469627839657796302999980317986347228265883834495 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G003082F02AtanH4 : Rat := ((13276973197003361011762967 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G003082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G003082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G003082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G003082F02AtanP1 : Rat := ((2356757639728878889441 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G003082F02AtanP2 : Rat := ((5554306572420436102723090815070745501292481 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G003082F02AtanP3 : Rat := ((13090154447948186310924687685994424414831691456842369381403593121 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G003082F02AtanP4 : Rat := ((30850321500432853201098627337073538137420077937404832416477456205277154430841507135361 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G003082F02AtanP5 : Rat := ((72706730884237216662388096011070038244678284075505508684959374548423690485183545584695453932587602940623201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G003082F02AtanP6 : Rat := ((171352143471137686318969707670037077252654908610210165105142820932630677220584957771811033715018045735598420488188143609318520641 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G003082F02AtanH6_exact : hsum (-q11EdgeS003G003082F02AtanDown ^ 2) 6 0 = q11EdgeS003G003082F02AtanH6 := by
  have hBridge1 : q11EdgeS003G003082F02AtanDown = N3.frac (48546448271) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48546448271 : Int) * (48546448271 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2356757639728878889441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G003082F02AtanDown * q11EdgeS003G003082F02AtanDown) = N3.frac (2356757639728878889441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F02AtanDown ^ 2) = (q11EdgeS003G003082F02AtanDown * q11EdgeS003G003082F02AtanDown) := pow_two q11EdgeS003G003082F02AtanDown
  have hBridge8 : (q11EdgeS003G003082F02AtanDown ^ 2) = N3.frac (2356757639728878889441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082F02AtanDown ^ 2)) = N3.frac (-2356757639728878889441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2356757639728878889441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G003082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G003082F02AtanH5_exact : hsum (-q11EdgeS003G003082F02AtanDown ^ 2) 5 1 = q11EdgeS003G003082F02AtanH5 := by
  have hBridge1 : q11EdgeS003G003082F02AtanDown = N3.frac (48546448271) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48546448271 : Int) * (48546448271 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2356757639728878889441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G003082F02AtanDown * q11EdgeS003G003082F02AtanDown) = N3.frac (2356757639728878889441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F02AtanDown ^ 2) = (q11EdgeS003G003082F02AtanDown * q11EdgeS003G003082F02AtanDown) := pow_two q11EdgeS003G003082F02AtanDown
  have hBridge8 : (q11EdgeS003G003082F02AtanDown ^ 2) = N3.frac (2356757639728878889441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082F02AtanDown ^ 2)) = N3.frac (-2356757639728878889441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2356757639728878889441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2356757639728878889441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G003082F02AtanDown ^ 2)) * q11EdgeS003G003082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G003082F02AtanDown ^ 2)) * q11EdgeS003G003082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G003082F02AtanDown ^ 2)) * q11EdgeS003G003082F02AtanH6)) = q11EdgeS003G003082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082F02AtanDown ^ 2) 5 0 q11EdgeS003G003082F02AtanH6 q11EdgeS003G003082F02AtanH5 q11EdgeS003G003082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_dfff1afa219df688 : q11EdgeS003G003082F02AtanH4 = N3.frac (13276973197003361011762967) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G003082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082F02AtanH4_exact : hsum (-q11EdgeS003G003082F02AtanDown ^ 2) 4 2 = q11EdgeS003G003082F02AtanH4 := by
  have hBridge1 : q11EdgeS003G003082F02AtanDown = N3.frac (48546448271) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48546448271 : Int) * (48546448271 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2356757639728878889441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G003082F02AtanDown * q11EdgeS003G003082F02AtanDown) = N3.frac (2356757639728878889441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F02AtanDown ^ 2) = (q11EdgeS003G003082F02AtanDown * q11EdgeS003G003082F02AtanDown) := pow_two q11EdgeS003G003082F02AtanDown
  have hBridge8 : (q11EdgeS003G003082F02AtanDown ^ 2) = N3.frac (2356757639728878889441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082F02AtanDown ^ 2)) = N3.frac (-2356757639728878889441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2356757639728878889441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082F02AtanH4 = N3.frac (13276973197003361011762967) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dfff1afa219df688
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2356757639728878889441 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2356757639728878889441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G003082F02AtanDown ^ 2)) * q11EdgeS003G003082F02AtanH5) = N3.frac (-2356757639728878889441) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2356757639728878889441 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13276973197003361011762967 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G003082F02AtanDown ^ 2)) * q11EdgeS003G003082F02AtanH5)) = N3.frac (13276973197003361011762967) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13276973197003361011762967 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13276973197003361011762967 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G003082F02AtanDown ^ 2)) * q11EdgeS003G003082F02AtanH5)) = q11EdgeS003G003082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082F02AtanDown ^ 2) 4 1 q11EdgeS003G003082F02AtanH5 q11EdgeS003G003082F02AtanH4 q11EdgeS003G003082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ab7e4d575e3f15e3 : q11EdgeS003G003082F02AtanH3 = N3.frac (144469627839657796302999980317986347228265883834495) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G003082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082F02AtanH3_exact : hsum (-q11EdgeS003G003082F02AtanDown ^ 2) 3 3 = q11EdgeS003G003082F02AtanH3 := by
  have hBridge1 : q11EdgeS003G003082F02AtanDown = N3.frac (48546448271) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48546448271 : Int) * (48546448271 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2356757639728878889441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G003082F02AtanDown * q11EdgeS003G003082F02AtanDown) = N3.frac (2356757639728878889441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F02AtanDown ^ 2) = (q11EdgeS003G003082F02AtanDown * q11EdgeS003G003082F02AtanDown) := pow_two q11EdgeS003G003082F02AtanDown
  have hBridge8 : (q11EdgeS003G003082F02AtanDown ^ 2) = N3.frac (2356757639728878889441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082F02AtanDown ^ 2)) = N3.frac (-2356757639728878889441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2356757639728878889441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082F02AtanH3 = N3.frac (144469627839657796302999980317986347228265883834495) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ab7e4d575e3f15e3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082F02AtanH4 = N3.frac (13276973197003361011762967) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dfff1afa219df688
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2356757639728878889441 : Int) * (13276973197003361011762967 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-31290608014513228452116874417953102524491131447 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G003082F02AtanDown ^ 2)) * q11EdgeS003G003082F02AtanH4) = N3.frac (-31290608014513228452116874417953102524491131447) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-31290608014513228452116874417953102524491131447 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144469627839657796302999980317986347228265883834495 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G003082F02AtanDown ^ 2)) * q11EdgeS003G003082F02AtanH4)) = N3.frac (144469627839657796302999980317986347228265883834495) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144469627839657796302999980317986347228265883834495 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144469627839657796302999980317986347228265883834495 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G003082F02AtanDown ^ 2)) * q11EdgeS003G003082F02AtanH4)) = q11EdgeS003G003082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082F02AtanDown ^ 2) 3 2 q11EdgeS003G003082F02AtanH4 q11EdgeS003G003082F02AtanH3 q11EdgeS003G003082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b3f111660e3b8084 : q11EdgeS003G003082F02AtanH2 = N3.frac (1222722616395820833198821540450752171497852636308528081233818797344550168293) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G003082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082F02AtanH2_exact : hsum (-q11EdgeS003G003082F02AtanDown ^ 2) 2 4 = q11EdgeS003G003082F02AtanH2 := by
  have hBridge1 : q11EdgeS003G003082F02AtanDown = N3.frac (48546448271) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48546448271 : Int) * (48546448271 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2356757639728878889441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G003082F02AtanDown * q11EdgeS003G003082F02AtanDown) = N3.frac (2356757639728878889441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F02AtanDown ^ 2) = (q11EdgeS003G003082F02AtanDown * q11EdgeS003G003082F02AtanDown) := pow_two q11EdgeS003G003082F02AtanDown
  have hBridge8 : (q11EdgeS003G003082F02AtanDown ^ 2) = N3.frac (2356757639728878889441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082F02AtanDown ^ 2)) = N3.frac (-2356757639728878889441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2356757639728878889441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082F02AtanH2 = N3.frac (1222722616395820833198821540450752171497852636308528081233818797344550168293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b3f111660e3b8084
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082F02AtanH3 = N3.frac (144469627839657796302999980317986347228265883834495) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ab7e4d575e3f15e3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2356757639728878889441 : Int) * (144469627839657796302999980317986347228265883834495 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-340479899119901440480725512818071994118740845255171348890860030247067295 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G003082F02AtanDown ^ 2)) * q11EdgeS003G003082F02AtanH3) = N3.frac (-340479899119901440480725512818071994118740845255171348890860030247067295) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-340479899119901440480725512818071994118740845255171348890860030247067295 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222722616395820833198821540450752171497852636308528081233818797344550168293 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G003082F02AtanDown ^ 2)) * q11EdgeS003G003082F02AtanH3)) = N3.frac (1222722616395820833198821540450752171497852636308528081233818797344550168293) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222722616395820833198821540450752171497852636308528081233818797344550168293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222722616395820833198821540450752171497852636308528081233818797344550168293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G003082F02AtanDown ^ 2)) * q11EdgeS003G003082F02AtanH3)) = q11EdgeS003G003082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082F02AtanDown ^ 2) 2 3 q11EdgeS003G003082F02AtanH3 q11EdgeS003G003082F02AtanH2 q11EdgeS003G003082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6917a0101eb4f6c0 : q11EdgeS003G003082F02AtanH1 = N3.frac (2464183365621191011067200423407602066334696627947903062969470408017193153274436645969795098921051067) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G003082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082F02AtanH1_exact : hsum (-q11EdgeS003G003082F02AtanDown ^ 2) 1 5 = q11EdgeS003G003082F02AtanH1 := by
  have hBridge1 : q11EdgeS003G003082F02AtanDown = N3.frac (48546448271) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48546448271 : Int) * (48546448271 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2356757639728878889441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G003082F02AtanDown * q11EdgeS003G003082F02AtanDown) = N3.frac (2356757639728878889441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F02AtanDown ^ 2) = (q11EdgeS003G003082F02AtanDown * q11EdgeS003G003082F02AtanDown) := pow_two q11EdgeS003G003082F02AtanDown
  have hBridge8 : (q11EdgeS003G003082F02AtanDown ^ 2) = N3.frac (2356757639728878889441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082F02AtanDown ^ 2)) = N3.frac (-2356757639728878889441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2356757639728878889441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082F02AtanH1 = N3.frac (2464183365621191011067200423407602066334696627947903062969470408017193153274436645969795098921051067) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6917a0101eb4f6c0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082F02AtanH2 = N3.frac (1222722616395820833198821540450752171497852636308528081233818797344550168293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b3f111660e3b8084
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2356757639728878889441 : Int) * (1222722616395820833198821540450752171497852636308528081233818797344550168293 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-2881660867460134099049647218230626031427095374030886319362649017470630002203189306726111490694213 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G003082F02AtanDown ^ 2)) * q11EdgeS003G003082F02AtanH2) = N3.frac (-2881660867460134099049647218230626031427095374030886319362649017470630002203189306726111490694213) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-2881660867460134099049647218230626031427095374030886319362649017470630002203189306726111490694213 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2464183365621191011067200423407602066334696627947903062969470408017193153274436645969795098921051067 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G003082F02AtanDown ^ 2)) * q11EdgeS003G003082F02AtanH2)) = N3.frac (2464183365621191011067200423407602066334696627947903062969470408017193153274436645969795098921051067) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2464183365621191011067200423407602066334696627947903062969470408017193153274436645969795098921051067 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2464183365621191011067200423407602066334696627947903062969470408017193153274436645969795098921051067 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G003082F02AtanDown ^ 2)) * q11EdgeS003G003082F02AtanH2)) = q11EdgeS003G003082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082F02AtanDown ^ 2) 1 4 q11EdgeS003G003082F02AtanH2 q11EdgeS003G003082F02AtanH1 q11EdgeS003G003082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_05c806b420371248 : q11EdgeS003G003082F02AtanH0 = N3.frac (8941688344598517700027236213486983850987089793169608820028965557858123133598353228074517635677821261025211239633518656464293) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G003082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082F02AtanH0_exact : hsum (-q11EdgeS003G003082F02AtanDown ^ 2) 0 6 = q11EdgeS003G003082F02AtanH0 := by
  have hBridge1 : q11EdgeS003G003082F02AtanDown = N3.frac (48546448271) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48546448271 : Int) * (48546448271 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2356757639728878889441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G003082F02AtanDown * q11EdgeS003G003082F02AtanDown) = N3.frac (2356757639728878889441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F02AtanDown ^ 2) = (q11EdgeS003G003082F02AtanDown * q11EdgeS003G003082F02AtanDown) := pow_two q11EdgeS003G003082F02AtanDown
  have hBridge8 : (q11EdgeS003G003082F02AtanDown ^ 2) = N3.frac (2356757639728878889441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082F02AtanDown ^ 2)) = N3.frac (-2356757639728878889441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2356757639728878889441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082F02AtanH0 = N3.frac (8941688344598517700027236213486983850987089793169608820028965557858123133598353228074517635677821261025211239633518656464293) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_05c806b420371248
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082F02AtanH1 = N3.frac (2464183365621191011067200423407602066334696627947903062969470408017193153274436645969795098921051067) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6917a0101eb4f6c0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2356757639728878889441 : Int) * (2464183365621191011067200423407602066334696627947903062969470408017193153274436645969795098921051067 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-5807482972620563130523717503452293565340778983650651929269112555220876690001511317203513437856324900193251252051408083547 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G003082F02AtanDown ^ 2)) * q11EdgeS003G003082F02AtanH1) = N3.frac (-5807482972620563130523717503452293565340778983650651929269112555220876690001511317203513437856324900193251252051408083547) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-5807482972620563130523717503452293565340778983650651929269112555220876690001511317203513437856324900193251252051408083547 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8941688344598517700027236213486983850987089793169608820028965557858123133598353228074517635677821261025211239633518656464293 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G003082F02AtanDown ^ 2)) * q11EdgeS003G003082F02AtanH1)) = N3.frac (8941688344598517700027236213486983850987089793169608820028965557858123133598353228074517635677821261025211239633518656464293) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8941688344598517700027236213486983850987089793169608820028965557858123133598353228074517635677821261025211239633518656464293 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8941688344598517700027236213486983850987089793169608820028965557858123133598353228074517635677821261025211239633518656464293 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G003082F02AtanDown ^ 2)) * q11EdgeS003G003082F02AtanH1)) = q11EdgeS003G003082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082F02AtanDown ^ 2) 0 5 q11EdgeS003G003082F02AtanH1 q11EdgeS003G003082F02AtanH0 q11EdgeS003G003082F02AtanH1_exact hBridge33
theorem q11EdgeS003G003082F02AtanP0_exact : (q11EdgeS003G003082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G003082F02AtanP0 := by
  have hBridge1 : q11EdgeS003G003082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G003082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d66b15105413aaac : q11EdgeS003G003082F02AtanP1 = N3.frac (2356757639728878889441) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G003082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082F02AtanP1_exact : (q11EdgeS003G003082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G003082F02AtanP1 := by
  have hBridge1 : q11EdgeS003G003082F02AtanP1 = N3.frac (2356757639728878889441) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d66b15105413aaac
  have hBridge2 : q11EdgeS003G003082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G003082F02AtanDown = N3.frac (48546448271) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48546448271 : Int) * (48546448271 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2356757639728878889441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G003082F02AtanDown * q11EdgeS003G003082F02AtanDown) = N3.frac (2356757639728878889441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082F02AtanDown ^ 2) = (q11EdgeS003G003082F02AtanDown * q11EdgeS003G003082F02AtanDown) := pow_two q11EdgeS003G003082F02AtanDown
  have hBridge10 : (q11EdgeS003G003082F02AtanDown ^ 2) = N3.frac (2356757639728878889441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2356757639728878889441 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2356757639728878889441 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082F02AtanP0 * (q11EdgeS003G003082F02AtanDown ^ 2)) = N3.frac (2356757639728878889441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2356757639728878889441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2356757639728878889441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082F02AtanP0 * (q11EdgeS003G003082F02AtanDown ^ 2)) = q11EdgeS003G003082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082F02AtanDown ^ 2) 0 q11EdgeS003G003082F02AtanP0 q11EdgeS003G003082F02AtanP1 q11EdgeS003G003082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9bbd2facd26d8fdc : q11EdgeS003G003082F02AtanP2 = N3.frac (5554306572420436102723090815070745501292481) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G003082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082F02AtanP2_exact : (q11EdgeS003G003082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G003082F02AtanP2 := by
  have hBridge1 : q11EdgeS003G003082F02AtanP2 = N3.frac (5554306572420436102723090815070745501292481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9bbd2facd26d8fdc
  have hBridge2 : q11EdgeS003G003082F02AtanP1 = N3.frac (2356757639728878889441) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d66b15105413aaac
  have hBridge3 : q11EdgeS003G003082F02AtanDown = N3.frac (48546448271) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48546448271 : Int) * (48546448271 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2356757639728878889441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G003082F02AtanDown * q11EdgeS003G003082F02AtanDown) = N3.frac (2356757639728878889441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082F02AtanDown ^ 2) = (q11EdgeS003G003082F02AtanDown * q11EdgeS003G003082F02AtanDown) := pow_two q11EdgeS003G003082F02AtanDown
  have hBridge10 : (q11EdgeS003G003082F02AtanDown ^ 2) = N3.frac (2356757639728878889441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2356757639728878889441 : Int) * (2356757639728878889441 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (5554306572420436102723090815070745501292481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082F02AtanP1 * (q11EdgeS003G003082F02AtanDown ^ 2)) = N3.frac (5554306572420436102723090815070745501292481) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5554306572420436102723090815070745501292481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (5554306572420436102723090815070745501292481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082F02AtanP1 * (q11EdgeS003G003082F02AtanDown ^ 2)) = q11EdgeS003G003082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082F02AtanDown ^ 2) 1 q11EdgeS003G003082F02AtanP1 q11EdgeS003G003082F02AtanP2 q11EdgeS003G003082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8c04cc24144b2aa1 : q11EdgeS003G003082F02AtanP3 = N3.frac (13090154447948186310924687685994424414831691456842369381403593121) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G003082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082F02AtanP3_exact : (q11EdgeS003G003082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G003082F02AtanP3 := by
  have hBridge1 : q11EdgeS003G003082F02AtanP3 = N3.frac (13090154447948186310924687685994424414831691456842369381403593121) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8c04cc24144b2aa1
  have hBridge2 : q11EdgeS003G003082F02AtanP2 = N3.frac (5554306572420436102723090815070745501292481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9bbd2facd26d8fdc
  have hBridge3 : q11EdgeS003G003082F02AtanDown = N3.frac (48546448271) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48546448271 : Int) * (48546448271 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2356757639728878889441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G003082F02AtanDown * q11EdgeS003G003082F02AtanDown) = N3.frac (2356757639728878889441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082F02AtanDown ^ 2) = (q11EdgeS003G003082F02AtanDown * q11EdgeS003G003082F02AtanDown) := pow_two q11EdgeS003G003082F02AtanDown
  have hBridge10 : (q11EdgeS003G003082F02AtanDown ^ 2) = N3.frac (2356757639728878889441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5554306572420436102723090815070745501292481 : Int) * (2356757639728878889441 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (13090154447948186310924687685994424414831691456842369381403593121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082F02AtanP2 * (q11EdgeS003G003082F02AtanDown ^ 2)) = N3.frac (13090154447948186310924687685994424414831691456842369381403593121) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13090154447948186310924687685994424414831691456842369381403593121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (13090154447948186310924687685994424414831691456842369381403593121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082F02AtanP2 * (q11EdgeS003G003082F02AtanDown ^ 2)) = q11EdgeS003G003082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082F02AtanDown ^ 2) 2 q11EdgeS003G003082F02AtanP2 q11EdgeS003G003082F02AtanP3 q11EdgeS003G003082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fe4c2e5f57b6ce69 : q11EdgeS003G003082F02AtanP4 = N3.frac (30850321500432853201098627337073538137420077937404832416477456205277154430841507135361) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G003082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082F02AtanP4_exact : (q11EdgeS003G003082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G003082F02AtanP4 := by
  have hBridge1 : q11EdgeS003G003082F02AtanP4 = N3.frac (30850321500432853201098627337073538137420077937404832416477456205277154430841507135361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fe4c2e5f57b6ce69
  have hBridge2 : q11EdgeS003G003082F02AtanP3 = N3.frac (13090154447948186310924687685994424414831691456842369381403593121) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8c04cc24144b2aa1
  have hBridge3 : q11EdgeS003G003082F02AtanDown = N3.frac (48546448271) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48546448271 : Int) * (48546448271 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2356757639728878889441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G003082F02AtanDown * q11EdgeS003G003082F02AtanDown) = N3.frac (2356757639728878889441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082F02AtanDown ^ 2) = (q11EdgeS003G003082F02AtanDown * q11EdgeS003G003082F02AtanDown) := pow_two q11EdgeS003G003082F02AtanDown
  have hBridge10 : (q11EdgeS003G003082F02AtanDown ^ 2) = N3.frac (2356757639728878889441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13090154447948186310924687685994424414831691456842369381403593121 : Int) * (2356757639728878889441 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (30850321500432853201098627337073538137420077937404832416477456205277154430841507135361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082F02AtanP3 * (q11EdgeS003G003082F02AtanDown ^ 2)) = N3.frac (30850321500432853201098627337073538137420077937404832416477456205277154430841507135361) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30850321500432853201098627337073538137420077937404832416477456205277154430841507135361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (30850321500432853201098627337073538137420077937404832416477456205277154430841507135361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082F02AtanP3 * (q11EdgeS003G003082F02AtanDown ^ 2)) = q11EdgeS003G003082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082F02AtanDown ^ 2) 3 q11EdgeS003G003082F02AtanP3 q11EdgeS003G003082F02AtanP4 q11EdgeS003G003082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b69543c265d97fd7 : q11EdgeS003G003082F02AtanP5 = N3.frac (72706730884237216662388096011070038244678284075505508684959374548423690485183545584695453932587602940623201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G003082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082F02AtanP5_exact : (q11EdgeS003G003082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G003082F02AtanP5 := by
  have hBridge1 : q11EdgeS003G003082F02AtanP5 = N3.frac (72706730884237216662388096011070038244678284075505508684959374548423690485183545584695453932587602940623201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b69543c265d97fd7
  have hBridge2 : q11EdgeS003G003082F02AtanP4 = N3.frac (30850321500432853201098627337073538137420077937404832416477456205277154430841507135361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fe4c2e5f57b6ce69
  have hBridge3 : q11EdgeS003G003082F02AtanDown = N3.frac (48546448271) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48546448271 : Int) * (48546448271 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2356757639728878889441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G003082F02AtanDown * q11EdgeS003G003082F02AtanDown) = N3.frac (2356757639728878889441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082F02AtanDown ^ 2) = (q11EdgeS003G003082F02AtanDown * q11EdgeS003G003082F02AtanDown) := pow_two q11EdgeS003G003082F02AtanDown
  have hBridge10 : (q11EdgeS003G003082F02AtanDown ^ 2) = N3.frac (2356757639728878889441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30850321500432853201098627337073538137420077937404832416477456205277154430841507135361 : Int) * (2356757639728878889441 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (72706730884237216662388096011070038244678284075505508684959374548423690485183545584695453932587602940623201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082F02AtanP4 * (q11EdgeS003G003082F02AtanDown ^ 2)) = N3.frac (72706730884237216662388096011070038244678284075505508684959374548423690485183545584695453932587602940623201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (72706730884237216662388096011070038244678284075505508684959374548423690485183545584695453932587602940623201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (72706730884237216662388096011070038244678284075505508684959374548423690485183545584695453932587602940623201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082F02AtanP4 * (q11EdgeS003G003082F02AtanDown ^ 2)) = q11EdgeS003G003082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082F02AtanDown ^ 2) 4 q11EdgeS003G003082F02AtanP4 q11EdgeS003G003082F02AtanP5 q11EdgeS003G003082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d6dd3e27c21e4a74 : q11EdgeS003G003082F02AtanP6 = N3.frac (171352143471137686318969707670037077252654908610210165105142820932630677220584957771811033715018045735598420488188143609318520641) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G003082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082F02AtanP6_exact : (q11EdgeS003G003082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G003082F02AtanP6 := by
  have hBridge1 : q11EdgeS003G003082F02AtanP6 = N3.frac (171352143471137686318969707670037077252654908610210165105142820932630677220584957771811033715018045735598420488188143609318520641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d6dd3e27c21e4a74
  have hBridge2 : q11EdgeS003G003082F02AtanP5 = N3.frac (72706730884237216662388096011070038244678284075505508684959374548423690485183545584695453932587602940623201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b69543c265d97fd7
  have hBridge3 : q11EdgeS003G003082F02AtanDown = N3.frac (48546448271) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48546448271 : Int) * (48546448271 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2356757639728878889441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G003082F02AtanDown * q11EdgeS003G003082F02AtanDown) = N3.frac (2356757639728878889441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082F02AtanDown ^ 2) = (q11EdgeS003G003082F02AtanDown * q11EdgeS003G003082F02AtanDown) := pow_two q11EdgeS003G003082F02AtanDown
  have hBridge10 : (q11EdgeS003G003082F02AtanDown ^ 2) = N3.frac (2356757639728878889441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (72706730884237216662388096011070038244678284075505508684959374548423690485183545584695453932587602940623201 : Int) * (2356757639728878889441 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (171352143471137686318969707670037077252654908610210165105142820932630677220584957771811033715018045735598420488188143609318520641 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082F02AtanP5 * (q11EdgeS003G003082F02AtanDown ^ 2)) = N3.frac (171352143471137686318969707670037077252654908610210165105142820932630677220584957771811033715018045735598420488188143609318520641) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (171352143471137686318969707670037077252654908610210165105142820932630677220584957771811033715018045735598420488188143609318520641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (171352143471137686318969707670037077252654908610210165105142820932630677220584957771811033715018045735598420488188143609318520641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082F02AtanP5 * (q11EdgeS003G003082F02AtanDown ^ 2)) = q11EdgeS003G003082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082F02AtanDown ^ 2) 5 q11EdgeS003G003082F02AtanP5 q11EdgeS003G003082F02AtanP6 q11EdgeS003G003082F02AtanP5_exact hBridge19
def q11EdgeS003G003082F02AtanSeries : QI := ⟨((6822130080366409196473872070375346216672099888290318108393705341993950193391929407945729245527250751991198769766813974530762761242112843335552475933291687883449 : Rat) / (45045 * 2 ^ 520)), ((6822130080507028417570324066623563831777370188109530780691482233024816877854487938958555641008772102595204093323510734666880706342224999499960532058540702518599 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G003082F02AtanShifted : QI := ⟨((6822130080366409196473872070375346216672099888290318108393705341993950193391929407945729245527250751991198769766813974530762761242112843335552475933291687883449 : Rat) / (45045 * 2 ^ 520)), ((6822130080507028417570324066623563831777370188109530780691482233024816877854487938958555641008772102595204093323510734666880706342224999499960532058540702518599 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G003082F02AtanPositive : QI := ⟨((4502152790872858273904095295957609495009517655084711216792028621229283240753351006734822468970199560015291830094370600291750419463287647576065672226027311977069653166399905557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4502152790875540372709895047673263408538602234620305509737461878785593029741044651207142231719335338304584300474976008220379316671819700460932643356376797473333033078984843499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS003G003082F02AtanValue : QI := ⟨((419648471895 : Rat) / 274877906944), ((839296943791 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_9206927e4ef2dfb0 : q11EdgeS003G003082F02AtanSeries.lo = N3.frac (6822130080366409196473872070375346216672099888290318108393705341993950193391929407945729245527250751991198769766813974530762761242112843335552475933291687883449) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G003082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_74cbf65a6060d190 : q11EdgeS003G003082F02AtanSeries.hi = N3.frac (6822130080507028417570324066623563831777370188109530780691482233024816877854487938958555641008772102595204093323510734666880706342224999499960532058540702518599) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G003082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082F02AtanSeries_exact : atser q11EdgeS003G003082F02AtanRatio = q11EdgeS003G003082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G003082F02AtanRatio q11EdgeS003G003082F02AtanDown q11EdgeS003G003082F02AtanUp q11EdgeS003G003082F02AtanH0 q11EdgeS003G003082F02AtanP6 q11EdgeS003G003082F02AtanSeries
    q11EdgeS003G003082F02AtanDown_exact q11EdgeS003G003082F02AtanUp_exact q11EdgeS003G003082F02AtanH0_exact q11EdgeS003G003082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082F02AtanDown = N3.frac (48546448271) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G003082F02AtanUp = N3.frac (3034153017) (68719476736) := rfl
  have hBridge6 : q11EdgeS003G003082F02AtanH0 = N3.frac (8941688344598517700027236213486983850987089793169608820028965557858123133598353228074517635677821261025211239633518656464293) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_05c806b420371248
  have hBridge7 : q11EdgeS003G003082F02AtanP6 = N3.frac (171352143471137686318969707670037077252654908610210165105142820932630677220584957771811033715018045735598420488188143609318520641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d6dd3e27c21e4a74
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (48546448271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48546448271 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G003082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (48546448271 : Int) * (8941688344598517700027236213486983850987089793169608820028965557858123133598353228074517635677821261025211239633518656464293 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (434087210676455561787650118129143774053757126932940503710841525176200032262380877077505435333710573870344405871716398453757219883087403 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G003082F02AtanDown * q11EdgeS003G003082F02AtanH0) = N3.frac (434087210676455561787650118129143774053757126932940503710841525176200032262380877077505435333710573870344405871716398453757219883087403) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (48546448271 : Int) * (171352143471137686318969707670037077252654908610210165105142820932630677220584957771811033715018045735598420488188143609318520641 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (8318537969146556070402487319419446907498042318259800282715185232472971147636825708829943770233160513134740863459132280245300795860552261711 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G003082F02AtanDown * q11EdgeS003G003082F02AtanP6) = N3.frac (8318537969146556070402487319419446907498042318259800282715185232472971147636825708829943770233160513134740863459132280245300795860552261711) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (8318537969146556070402487319419446907498042318259800282715185232472971147636825708829943770233160513134740863459132280245300795860552261711 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (8318537969146556070402487319419446907498042318259800282715185232472971147636825708829943770233160513134740863459132280245300795860552261711 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G003082F02AtanDown * q11EdgeS003G003082F02AtanP6) / (13 : Rat)) = N3.frac (8318537969146556070402487319419446907498042318259800282715185232472971147636825708829943770233160513134740863459132280245300795860552261711) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((434087210676455561787650118129143774053757126932940503710841525176200032262380877077505435333710573870344405871716398453757219883087403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (8318537969146556070402487319419446907498042318259800282715185232472971147636825708829943770233160513134740863459132280245300795860552261711 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6822130080366409196473872070375346216672099888290318108393705341993950193391929407945729245527250751991198769766813974530762761242112843335552475933291687883449 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G003082F02AtanDown * q11EdgeS003G003082F02AtanH0) - ((q11EdgeS003G003082F02AtanDown * q11EdgeS003G003082F02AtanP6) / (13 : Rat))) = N3.frac (6822130080366409196473872070375346216672099888290318108393705341993950193391929407945729245527250751991198769766813974530762761242112843335552475933291687883449) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((434087210676455561787650118129143774053757126932940503710841525176200032262380877077505435333710573870344405871716398453757219883087403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (8318537969146556070402487319419446907498042318259800282715185232472971147636825708829943770233160513134740863459132280245300795860552261711 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6822130080366409254121340196560979784561337011867085177355138607534366152608163068983419298650452914182709097482616330554516945013899545435486991246918861540679 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G003082F02AtanDown * q11EdgeS003G003082F02AtanH0) + ((q11EdgeS003G003082F02AtanDown * q11EdgeS003G003082F02AtanP6) / (13 : Rat))) = N3.frac (6822130080366409254121340196560979784561337011867085177355138607534366152608163068983419298650452914182709097482616330554516945013899545435486991246918861540679) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((3034153017 : Int) * 1099511627776 - (48546448271 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G003082F02AtanUp - q11EdgeS003G003082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((6822130080366409254121340196560979784561337011867085177355138607534366152608163068983419298650452914182709097482616330554516945013899545435486991246918861540679 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6822130080507028417570324066623563831777370188109530780691482233024816877854487938958555641008772102595204093323510734666880706342224999499960532058540702518599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G003082F02AtanDown * q11EdgeS003G003082F02AtanH0) + ((q11EdgeS003G003082F02AtanDown * q11EdgeS003G003082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G003082F02AtanUp - q11EdgeS003G003082F02AtanDown)) = N3.frac (6822130080507028417570324066623563831777370188109530780691482233024816877854487938958555641008772102595204093323510734666880706342224999499960532058540702518599) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G003082F02AtanSeries.lo = N3.frac (6822130080366409196473872070375346216672099888290318108393705341993950193391929407945729245527250751991198769766813974530762761242112843335552475933291687883449) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9206927e4ef2dfb0
  have hBridge52 : q11EdgeS003G003082F02AtanSeries.hi = N3.frac (6822130080507028417570324066623563831777370188109530780691482233024816877854487938958555641008772102595204093323510734666880706342224999499960532058540702518599) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_74cbf65a6060d190
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (6822130080366409196473872070375346216672099888290318108393705341993950193391929407945729245527250751991198769766813974530762761242112843335552475933291687883449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6822130080366409196473872070375346216672099888290318108393705341993950193391929407945729245527250751991198769766813974530762761242112843335552475933291687883449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G003082F02AtanDown * q11EdgeS003G003082F02AtanH0) - ((q11EdgeS003G003082F02AtanDown * q11EdgeS003G003082F02AtanP6) / (13 : Rat))) = q11EdgeS003G003082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (6822130080507028417570324066623563831777370188109530780691482233024816877854487938958555641008772102595204093323510734666880706342224999499960532058540702518599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6822130080507028417570324066623563831777370188109530780691482233024816877854487938958555641008772102595204093323510734666880706342224999499960532058540702518599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G003082F02AtanDown * q11EdgeS003G003082F02AtanH0) + ((q11EdgeS003G003082F02AtanDown * q11EdgeS003G003082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G003082F02AtanUp - q11EdgeS003G003082F02AtanDown)) = q11EdgeS003G003082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_09e943451cc4ba81 : q11EdgeS003G003082F02AtanShifted.lo = N3.frac (6822130080366409196473872070375346216672099888290318108393705341993950193391929407945729245527250751991198769766813974530762761242112843335552475933291687883449) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G003082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_45e20a60846a609a : q11EdgeS003G003082F02AtanShifted.hi = N3.frac (6822130080507028417570324066623563831777370188109530780691482233024816877854487938958555641008772102595204093323510734666880706342224999499960532058540702518599) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G003082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082F02AtanShifted_exact : atanS q11EdgeS003G003082F02AtanReduced = q11EdgeS003G003082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G003082F02AtanReduced q11EdgeS003G003082F02AtanRatio q11EdgeS003G003082F02AtanIndex q11EdgeS003G003082F02AtanSeries q11EdgeS003G003082F02AtanShifted
    q11EdgeS003G003082F02AtanIndex_exact q11EdgeS003G003082F02AtanRatio_exact q11EdgeS003G003082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082F02AtanSeries.lo = N3.frac (6822130080366409196473872070375346216672099888290318108393705341993950193391929407945729245527250751991198769766813974530762761242112843335552475933291687883449) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9206927e4ef2dfb0
  have hBridge5 : q11EdgeS003G003082F02AtanSeries.hi = N3.frac (6822130080507028417570324066623563831777370188109530780691482233024816877854487938958555641008772102595204093323510734666880706342224999499960532058540702518599) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_74cbf65a6060d190
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6822130080366409196473872070375346216672099888290318108393705341993950193391929407945729245527250751991198769766813974530762761242112843335552475933291687883449 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6822130080366409196473872070375346216672099888290318108393705341993950193391929407945729245527250751991198769766813974530762761242112843335552475933291687883449 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G003082F02AtanSeries.lo) = N3.frac (6822130080366409196473872070375346216672099888290318108393705341993950193391929407945729245527250751991198769766813974530762761242112843335552475933291687883449) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6822130080507028417570324066623563831777370188109530780691482233024816877854487938958555641008772102595204093323510734666880706342224999499960532058540702518599 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6822130080507028417570324066623563831777370188109530780691482233024816877854487938958555641008772102595204093323510734666880706342224999499960532058540702518599 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G003082F02AtanSeries.hi) = N3.frac (6822130080507028417570324066623563831777370188109530780691482233024816877854487938958555641008772102595204093323510734666880706342224999499960532058540702518599) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G003082F02AtanShifted.lo = N3.frac (6822130080366409196473872070375346216672099888290318108393705341993950193391929407945729245527250751991198769766813974530762761242112843335552475933291687883449) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_09e943451cc4ba81
  have hBridge17 : q11EdgeS003G003082F02AtanShifted.hi = N3.frac (6822130080507028417570324066623563831777370188109530780691482233024816877854487938958555641008772102595204093323510734666880706342224999499960532058540702518599) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_45e20a60846a609a
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (6822130080366409196473872070375346216672099888290318108393705341993950193391929407945729245527250751991198769766813974530762761242112843335552475933291687883449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6822130080366409196473872070375346216672099888290318108393705341993950193391929407945729245527250751991198769766813974530762761242112843335552475933291687883449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G003082F02AtanSeries.lo) = q11EdgeS003G003082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (6822130080507028417570324066623563831777370188109530780691482233024816877854487938958555641008772102595204093323510734666880706342224999499960532058540702518599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6822130080507028417570324066623563831777370188109530780691482233024816877854487938958555641008772102595204093323510734666880706342224999499960532058540702518599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G003082F02AtanSeries.hi) = q11EdgeS003G003082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G003082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_058cc7b9fe6a9e2f : q11EdgeS003G003082F02AtanPositive.lo = N3.frac (4502152790872858273904095295957609495009517655084711216792028621229283240753351006734822468970199560015291830094370600291750419463287647576065672226027311977069653166399905557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G003082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fc3ad8b830e4b583 : q11EdgeS003G003082F02AtanPositive.hi = N3.frac (4502152790875540372709895047673263408538602234620305509737461878785593029741044651207142231719335338304584300474976008220379316671819700460932643356376797473333033078984843499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G003082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082F02AtanPositive_exact : atanP q11EdgeS003G003082F02AtanMagnitude = q11EdgeS003G003082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G003082F02AtanMagnitude q11EdgeS003G003082F02AtanReduced q11EdgeS003G003082F02AtanShifted q11EdgeS003G003082F02AtanPositive
    q11EdgeS003G003082F02AtanReduced_exact q11EdgeS003G003082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082F02AtanMagnitude = N3.frac (1539878235725264157469) (67989839512500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (67989839512500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67989839512499999999 rfl
  have hInt7 : (1 : Int) * 67989839512500000000 < (1539878235725264157469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1471888396212764157468 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G003082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G003082F02AtanShifted.lo = N3.frac (6822130080366409196473872070375346216672099888290318108393705341993950193391929407945729245527250751991198769766813974530762761242112843335552475933291687883449) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_09e943451cc4ba81
  have hBridge24 : q11EdgeS003G003082F02AtanShifted.hi = N3.frac (6822130080507028417570324066623563831777370188109530780691482233024816877854487938958555641008772102595204093323510734666880706342224999499960532058540702518599) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_45e20a60846a609a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (6822130080507028417570324066623563831777370188109530780691482233024816877854487938958555641008772102595204093323510734666880706342224999499960532058540702518599 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4502152790872858273904095295957609495009517655084711216792028621229283240753351006734822468970199560015291830094370600291750419463287647576065672226027311977069653166399905557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G003082F02AtanShifted.hi) = N3.frac (4502152790872858273904095295957609495009517655084711216792028621229283240753351006734822468970199560015291830094370600291750419463287647576065672226027311977069653166399905557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (6822130080366409196473872070375346216672099888290318108393705341993950193391929407945729245527250751991198769766813974530762761242112843335552475933291687883449 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4502152790875540372709895047673263408538602234620305509737461878785593029741044651207142231719335338304584300474976008220379316671819700460932643356376797473333033078984843499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G003082F02AtanShifted.lo) = N3.frac (4502152790875540372709895047673263408538602234620305509737461878785593029741044651207142231719335338304584300474976008220379316671819700460932643356376797473333033078984843499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G003082F02AtanPositive.lo = N3.frac (4502152790872858273904095295957609495009517655084711216792028621229283240753351006734822468970199560015291830094370600291750419463287647576065672226027311977069653166399905557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_058cc7b9fe6a9e2f
  have hBridge46 : q11EdgeS003G003082F02AtanPositive.hi = N3.frac (4502152790875540372709895047673263408538602234620305509737461878785593029741044651207142231719335338304584300474976008220379316671819700460932643356376797473333033078984843499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fc3ad8b830e4b583
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4502152790872858273904095295957609495009517655084711216792028621229283240753351006734822468970199560015291830094370600291750419463287647576065672226027311977069653166399905557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4502152790872858273904095295957609495009517655084711216792028621229283240753351006734822468970199560015291830094370600291750419463287647576065672226027311977069653166399905557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G003082F02AtanShifted.hi) = q11EdgeS003G003082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4502152790875540372709895047673263408538602234620305509737461878785593029741044651207142231719335338304584300474976008220379316671819700460932643356376797473333033078984843499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4502152790875540372709895047673263408538602234620305509737461878785593029741044651207142231719335338304584300474976008220379316671819700460932643356376797473333033078984843499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G003082F02AtanShifted.lo) = q11EdgeS003G003082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G003082F02AtanValue_exact : atanI q11EdgeS003G003082F02AtanArgument = q11EdgeS003G003082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G003082F02AtanArgument q11EdgeS003G003082F02AtanMagnitude q11EdgeS003G003082F02AtanPositive q11EdgeS003G003082F02AtanValue
    q11EdgeS003G003082F02AtanMagnitude_exact q11EdgeS003G003082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082F02AtanArgument = N3.frac (1539878235725264157469) (67989839512500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (67989839512500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67989839512499999999 rfl
  have hInt7 : (0 : Int) * 67989839512500000000 ≤ (1539878235725264157469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1539878235725264157469 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G003082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G003082F02AtanPositive.lo = N3.frac (4502152790872858273904095295957609495009517655084711216792028621229283240753351006734822468970199560015291830094370600291750419463287647576065672226027311977069653166399905557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_058cc7b9fe6a9e2f
  have hBridge10 : q11EdgeS003G003082F02AtanPositive.hi = N3.frac (4502152790875540372709895047673263408538602234620305509737461878785593029741044651207142231719335338304584300474976008220379316671819700460932643356376797473333033078984843499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fc3ad8b830e4b583
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1678593887580 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4502152790872858273904095295957609495009517655084711216792028621229283240753351006734822468970199560015291830094370600291750419463287647576065672226027311977069653166399905557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 789292972433688197352102861585772946362578044004977743955043519973994572930423021724447041480050258194193340978391834237863570082363847017160862854848067520112748749737951232 rfl
  have hInt13 : (4502152790872858273904095295957609495009517655084711216792028621229283240753351006734822468970199560015291830094370600291750419463287647576065672226027311977069653166399905557 : Int) * 1099511627776 < ((1678593887580 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2159704626219946013342779736286211129869394775275219324890453673543812364250548284769890984696356796983040472752127033734340256339824303584582807650420770879887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS003G003082F02AtanPositive.lo) = N3.frac (1678593887580) 1099511627776 := root129_rdn_cert (1678593887580 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1678593887582 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4502152790875540372709895047673263408538602234620305509737461878785593029741044651207142231719335338304584300474976008220379316671819700460932643356376797473333033078984843499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 789294197601004705032503428342323634492424392693895236413974396038305901519578630306517339404247942536677859203128167850519726571175841164778666110231242425878453218101428223 rfl
  have hInt17 : (4502152790875540372709895047673263408538602234620305509737461878785593029741044651207142231719335338304584300474976008220379316671819700460932643356376797473333033078984843499 : Int) * 1099511627776 ≤ (1678593887582 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2159703401052629505662379169529660441739548426586301832431522797479501035661392676187820686772159112640555954527390700121684099851012309436965004395037595974121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS003G003082F02AtanPositive.hi) = N3.frac (1678593887582) 1099511627776 := root129_rup_cert (1678593887582 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G003082F02AtanValue.lo = N3.frac (419648471895) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G003082F02AtanValue.hi = N3.frac (839296943791) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1678593887580 : Int) * 274877906944 = (419648471895 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G003082F02AtanPositive.lo) = q11EdgeS003G003082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1678593887582 : Int) * 549755813888 = (839296943791 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G003082F02AtanPositive.hi) = q11EdgeS003G003082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G003082F02 : EV := ⟨⟨((878246725533 : Rat) / 274877906944), ((1756493451139 : Rat) / 549755813888)⟩, ⟨((872375605675 : Rat) / 549755813888), ((3489502422759 : Rat) / 2199023255552)⟩, ⟨((419648471895 : Rat) / 274877906944), ((839296943791 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G003082F02AtU_exact : edge q11EdgeS003G003082F02U q11EdgeS003G003082Y = q11EdgeS003G003082F02 := by
  refine q11Edge082_exact q11EdgeS003G003082F02U q11EdgeS003G003082Y q11EdgeS003G003082F02LogArgument q11EdgeS003G003082F02AtanArgument q11EdgeS003G003082F02LogValue q11EdgeS003G003082F02AtanValue q11EdgeS003G003082F02
    q11EdgeS003G003082F02LogArgument_exact q11EdgeS003G003082F02AtanArgument_exact q11EdgeS003G003082F02LogValue_exact q11EdgeS003G003082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082F02U = N3.frac (1539878235725264157469) (315320765905721405000) := rfl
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
  have hInt18 : (0 : Int) * 315320765905721405000 ≤ (1539878235725264157469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1539878235725264157469 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G003082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (63064153181144281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63064153181144280 rfl
  have hInt22 : (0 : Int) * 63064153181144281 ≤ (13597967902500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13597967902500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G003082F02LogValue.lo = N3.frac (872375605675) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G003082F02LogValue.hi = N3.frac (3489502422759) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (872375605675 : Int) * (549755813888 : Int) = (872375605675 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082F02LogValue.lo) = N3.frac (872375605675) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3489502422759 : Int) * (2199023255552 : Int) = (3489502422759 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082F02LogValue.hi) = N3.frac (3489502422759) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G003082F02AtanValue.lo = N3.frac (419648471895) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G003082F02AtanValue.hi = N3.frac (839296943791) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((872375605675 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (322619791787 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082F02LogValue.lo) - (1 : Rat)) = N3.frac (322619791787) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (173349424296287392481557872640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1539878235725264157469 : Int) * (322619791787 : Int) * (173349424296287392481557872640000 : Int) = (496795195787017627418222760907103 : Int) * 315320765905721405000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G003082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082F02LogValue.lo) - (1 : Rat))) = N3.frac (496795195787017627418222760907103) (173349424296287392481557872640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (63064153181144281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (541716950925898101504868352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (13597967902500000 : Int) * (419648471895 : Int) * (541716950925898101504868352 : Int) = (178323951598793229694921875 : Int) * 63064153181144281 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G003082Y * q11EdgeS003G003082F02AtanValue.lo) = N3.frac (178323951598793229694921875) (541716950925898101504868352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (173349424296287392481557872640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (541716950925898101504868352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (173349424296287392481557872640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((496795195787017627418222760907103 : Int) * 541716950925898101504868352 + (178323951598793229694921875 : Int) * 173349424296287392481557872640000) * (173349424296287392481557872640000 : Int) = (553858860298631460920597760907103 : Int) * 173349424296287392481557872640000 * 541716950925898101504868352 := rfl
  have hBridge57 : ((q11EdgeS003G003082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082F02AtanValue.lo)) = N3.frac (553858860298631460920597760907103) (173349424296287392481557872640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3489502422759 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1290479167207 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082F02LogValue.hi) - (1 : Rat)) = N3.frac (1290479167207) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (693397697185149569926231490560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1539878235725264157469 : Int) * (1290479167207 : Int) * (693397697185149569926231490560000 : Int) = (1987180783238923325580681628919083 : Int) * 315320765905721405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G003082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082F02LogValue.hi) - (1 : Rat))) = N3.frac (1987180783238923325580681628919083) (693397697185149569926231490560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (63064153181144281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1083433901851796203009736704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (13597967902500000 : Int) * (839296943791 : Int) * (1083433901851796203009736704 : Int) = (356647903198011395886796875 : Int) * 63064153181144281 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G003082Y * q11EdgeS003G003082F02AtanValue.hi) = N3.frac (356647903198011395886796875) (1083433901851796203009736704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (693397697185149569926231490560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1083433901851796203009736704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (693397697185149569926231490560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1987180783238923325580681628919083 : Int) * 1083433901851796203009736704 + (356647903198011395886796875 : Int) * 693397697185149569926231490560000) * (693397697185149569926231490560000 : Int) = (2215435441285650618948231628919083 : Int) * 693397697185149569926231490560000 * 1083433901851796203009736704 := rfl
  have hBridge77 : ((q11EdgeS003G003082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082F02AtanValue.hi)) = N3.frac (2215435441285650618948231628919083) (693397697185149569926231490560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (173349424296287392481557872640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3512986902132 : Int) * 173349424296287392481557872640000 ≤ (553858860298631460920597760907103 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 128158039375356635039877382012928 rfl
  have hInt80 : (553858860298631460920597760907103 : Int) * 1099511627776 < ((3512986902132 : Int)+1) * 173349424296287392481557872640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45191384920930757441680490627071 rfl
  have hBridge81 : (rdn ((q11EdgeS003G003082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082F02AtanValue.lo))) = N3.frac (3512986902132) 1099511627776 := root129_rdn_cert (3512986902132 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (693397697185149569926231490560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3512986902278 : Int)-1) * 693397697185149569926231490560000 < (2215435441285650618948231628919083 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 162716048921303962726176714129407 rfl
  have hInt84 : (2215435441285650618948231628919083 : Int) * 1099511627776 ≤ (3512986902278 : Int) * 693397697185149569926231490560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 530681648263845607200054776430592 rfl
  have hBridge85 : (rup ((q11EdgeS003G003082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082F02AtanValue.hi))) = N3.frac (3512986902278) 1099511627776 := root129_rup_cert (3512986902278 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G003082F02.g.lo = N3.frac (878246725533) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3512986902132 : Int) * 274877906944 = (878246725533 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G003082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082F02AtanValue.lo))) = q11EdgeS003G003082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G003082F02.g.hi = N3.frac (1756493451139) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3512986902278 : Int) * 549755813888 = (1756493451139 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G003082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082F02AtanValue.hi))) = q11EdgeS003G003082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G003082F02.l.lo = N3.frac (872375605675) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (872375605675 : Int) * 549755813888 = (872375605675 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082F02LogValue.lo) = q11EdgeS003G003082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G003082F02.l.hi = N3.frac (3489502422759) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3489502422759 : Int) * 2199023255552 = (3489502422759 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082F02LogValue.hi) = q11EdgeS003G003082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G003082F02.a.lo = N3.frac (419648471895) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (419648471895 : Int) * 274877906944 = (419648471895 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G003082F02AtanValue.lo = q11EdgeS003G003082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G003082F02.a.hi = N3.frac (839296943791) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (839296943791 : Int) * 549755813888 = (839296943791 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G003082F02AtanValue.hi = q11EdgeS003G003082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G003082F02_exact : edge (q11EdgeS003G003082X + frequencyEdge 2) q11EdgeS003G003082Y = q11EdgeS003G003082F02 := by
  rw [q11EdgeS003G003082F02U_exact]
  exact q11EdgeS003G003082F02AtU_exact

end Li2Lean.P0.Q11Data
end
