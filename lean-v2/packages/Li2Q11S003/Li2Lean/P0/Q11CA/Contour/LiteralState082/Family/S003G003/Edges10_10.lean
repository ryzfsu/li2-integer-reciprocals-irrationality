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
def q11EdgeS003G003082F01U : Rat := ((1224557469819542752469 : Rat) / 315320765905721405000)
def q11EdgeS003G003082F01LogArgument : Rat := ((1504163615167775865310770855046464605595961 : Rat) / 99427185411370758423280913475174025000000)
def q11EdgeS003G003082F01AtanArgument : Rat := ((1224557469819542752469 : Rat) / 67989839512500000000)
theorem q11EdgeS003G003082F01U_exact : q11EdgeS003G003082X + frequencyEdge 1 = q11EdgeS003G003082F01U := by
  have hBridge1 : q11EdgeS003G003082X = N3.frac (751576320960960644969) (315320765905721405000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751576320960960644969 : Int) * 2 + (3 : Int) * 315320765905721405000) * (315320765905721405000 : Int) = (1224557469819542752469 : Int) * 315320765905721405000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G003082X + frequencyEdge 1) = N3.frac (1224557469819542752469) (315320765905721405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G003082F01U = N3.frac (1224557469819542752469) (315320765905721405000) := rfl
  have hInt9 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1224557469819542752469 : Int) * 315320765905721405000 = (1224557469819542752469 : Int) * 315320765905721405000 := rfl
  have hBridge12 : (q11EdgeS003G003082X + frequencyEdge 1) = q11EdgeS003G003082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G003082F01LogArgument_exact : q11EdgeS003G003082F01U ^ 2 + q11EdgeS003G003082Y ^ 2 = q11EdgeS003G003082F01LogArgument := by
  have hBridge1 : q11EdgeS003G003082F01U = N3.frac (1224557469819542752469) (315320765905721405000) := rfl
  have hInt2 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1224557469819542752469 : Int) * (1224557469819542752469 : Int) * (99427185411370758423280913475174025000000 : Int) = (1499540996890840359073114605046464605595961 : Int) * 315320765905721405000 * 315320765905721405000 := rfl
  have hBridge6 : (q11EdgeS003G003082F01U * q11EdgeS003G003082F01U) = N3.frac (1499540996890840359073114605046464605595961) (99427185411370758423280913475174025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F01U ^ 2) = (q11EdgeS003G003082F01U * q11EdgeS003G003082F01U) := pow_two q11EdgeS003G003082F01U
  have hBridge8 : (q11EdgeS003G003082F01U ^ 2) = N3.frac (1499540996890840359073114605046464605595961) (99427185411370758423280913475174025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1499540996890840359073114605046464605595961 : Int) * 3977087416454830336931236539006961 + (184904731077420249506250000000000 : Int) * 99427185411370758423280913475174025000000) * (99427185411370758423280913475174025000000 : Int) = (1504163615167775865310770855046464605595961 : Int) * 99427185411370758423280913475174025000000 * 3977087416454830336931236539006961 := rfl
  have hBridge21 : ((q11EdgeS003G003082F01U ^ 2) + (q11EdgeS003G003082Y ^ 2)) = N3.frac (1504163615167775865310770855046464605595961) (99427185411370758423280913475174025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G003082F01LogArgument = N3.frac (1504163615167775865310770855046464605595961) (99427185411370758423280913475174025000000) := rfl
  have hInt23 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1504163615167775865310770855046464605595961 : Int) * 99427185411370758423280913475174025000000 = (1504163615167775865310770855046464605595961 : Int) * 99427185411370758423280913475174025000000 := rfl
  have hBridge26 : ((q11EdgeS003G003082F01U ^ 2) + (q11EdgeS003G003082Y ^ 2)) = q11EdgeS003G003082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G003082F01AtanArgument_exact : q11EdgeS003G003082F01U / q11EdgeS003G003082Y = q11EdgeS003G003082F01AtanArgument := by
  have hBridge1 : q11EdgeS003G003082F01U = N3.frac (1224557469819542752469) (315320765905721405000) := rfl
  have hBridge2 : q11EdgeS003G003082Y = N3.frac (13597967902500000) (63064153181144281) := rfl
  have hInt3 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (63064153181144281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (67989839512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13597967902500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1224557469819542752469 : Int) * 63064153181144281 * (67989839512500000000 : Int) = (1224557469819542752469 : Int) * 315320765905721405000 * (13597967902500000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G003082F01U / q11EdgeS003G003082Y) = N3.frac (1224557469819542752469) (67989839512500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G003082F01AtanArgument = N3.frac (1224557469819542752469) (67989839512500000000) := rfl
  have hInt10 : (67989839512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (67989839512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1224557469819542752469 : Int) * 67989839512500000000 = (1224557469819542752469 : Int) * 67989839512500000000 := rfl
  have hBridge13 : (q11EdgeS003G003082F01U / q11EdgeS003G003082Y) = q11EdgeS003G003082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G003082F01LogK : Int := 4
def q11EdgeS003G003082F01LogDown : Rat := ((519804197071 : Rat) / 549755813888)
def q11EdgeS003G003082F01LogUp : Rat := ((1039608394143 : Rat) / 1099511627776)
def q11EdgeS003G003082F01LogY : Rat := ((-29951616817 : Rat) / 1069560010959)
theorem q11EdgeS003G003082F01LogK_exact : logRed q11EdgeS003G003082F01LogArgument = q11EdgeS003G003082F01LogK := by
  have hBridge1 : q11EdgeS003G003082F01LogArgument = N3.frac (1504163615167775865310770855046464605595961) (99427185411370758423280913475174025000000) := rfl
  have hInt2 : (99427185411370758423280913475174025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-33996259788705509727265732256165563050359 : Int) * 1504163615167775865310770855046464605595961 + (514305386543850865952193396167636811311370 : Int) * 99427185411370758423280913475174025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G003082F01LogArgument.num = (1504163615167775865310770855046464605595961 : Int) ∧ q11EdgeS003G003082F01LogArgument.den = (99427185411370758423280913475174025000000 : Nat) := N3.canonical hInt2 (-33996259788705509727265732256165563050359) (514305386543850865952193396167636811311370) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1504163615167775865310770855046464605595961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1504163615167775865310770855046464605595961 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1504163615167775865310770855046464605595961 = 140 := N3.log2 hInt5 hInt6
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
  have hInt21 : (1504163615167775865310770855046464605595961 : Int) * 1 * (1590834966581932134772494615602784400000000 : Int) = (1504163615167775865310770855046464605595961 : Int) * 99427185411370758423280913475174025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G003082F01LogArgument / pow2z (4 : Int)) = N3.frac (1504163615167775865310770855046464605595961) (1590834966581932134772494615602784400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1590834966581932134772494615602784400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1590834966581932134772494615602784399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1504163615167775865310770855046464605595961 : Int) * 3 ≤ (4 : Int) * 1590834966581932134772494615602784400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1850849020824400943157665897271743783212117 rfl
  have hBridge42 : (q11EdgeS003G003082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1590834966581932134772494615602784400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1590834966581932134772494615602784399999999 rfl
  have hInt45 : (2 : Int) * 1590834966581932134772494615602784400000000 ≤ (1504163615167775865310770855046464605595961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1330820912339463326387323333933825016787883 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G003082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 136 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G003082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G003082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1504163615167775865310770855046464605595961 : Int) - (Nat.log2 99427185411370758423280913475174025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G003082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS003G003082F01LogDown_exact : rdn (q11EdgeS003G003082F01LogArgument / pow2z q11EdgeS003G003082F01LogK) = q11EdgeS003G003082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G003082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G003082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G003082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082F01LogArgument = N3.frac (1504163615167775865310770855046464605595961) (99427185411370758423280913475174025000000) := rfl
  have hInt10 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1590834966581932134772494615602784400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1504163615167775865310770855046464605595961 : Int) * 1 * (1590834966581932134772494615602784400000000 : Int) = (1504163615167775865310770855046464605595961 : Int) * 99427185411370758423280913475174025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082F01LogArgument / pow2z q11EdgeS003G003082F01LogK) = N3.frac (1504163615167775865310770855046464605595961) (1590834966581932134772494615602784400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1590834966581932134772494615602784400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1039608394142 : Int) * 1590834966581932134772494615602784400000000 ≤ (1504163615167775865310770855046464605595961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1369383706913549099325375184935932881012736 rfl
  have hInt18 : (1504163615167775865310770855046464605595961 : Int) * 1099511627776 < ((1039608394142 : Int)+1) * 1590834966581932134772494615602784400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221451259668383035447119430666851518987263 rfl
  have hBridge19 : (rdn (q11EdgeS003G003082F01LogArgument / pow2z q11EdgeS003G003082F01LogK)) = N3.frac (1039608394142) 1099511627776 := root129_rdn_cert (1039608394142 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G003082F01LogDown = N3.frac (519804197071) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1039608394142 : Int) * 549755813888 = (519804197071 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G003082F01LogArgument / pow2z q11EdgeS003G003082F01LogK)) = q11EdgeS003G003082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G003082F01LogUp_exact : rup (q11EdgeS003G003082F01LogArgument / pow2z q11EdgeS003G003082F01LogK) = q11EdgeS003G003082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G003082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G003082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G003082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082F01LogArgument = N3.frac (1504163615167775865310770855046464605595961) (99427185411370758423280913475174025000000) := rfl
  have hInt10 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1590834966581932134772494615602784400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1504163615167775865310770855046464605595961 : Int) * 1 * (1590834966581932134772494615602784400000000 : Int) = (1504163615167775865310770855046464605595961 : Int) * 99427185411370758423280913475174025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082F01LogArgument / pow2z q11EdgeS003G003082F01LogK) = N3.frac (1504163615167775865310770855046464605595961) (1590834966581932134772494615602784400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1590834966581932134772494615602784400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1039608394143 : Int)-1) * 1590834966581932134772494615602784400000000 < (1504163615167775865310770855046464605595961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1369383706913549099325375184935932881012735 rfl
  have hInt18 : (1504163615167775865310770855046464605595961 : Int) * 1099511627776 ≤ (1039608394143 : Int) * 1590834966581932134772494615602784400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 221451259668383035447119430666851518987264 rfl
  have hBridge19 : (rup (q11EdgeS003G003082F01LogArgument / pow2z q11EdgeS003G003082F01LogK)) = N3.frac (1039608394143) 1099511627776 := root129_rup_cert (1039608394143 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G003082F01LogUp = N3.frac (1039608394143) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1039608394143 : Int) * 1099511627776 = (1039608394143 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G003082F01LogArgument / pow2z q11EdgeS003G003082F01LogK)) = q11EdgeS003G003082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G003082F01LogY_exact : logCoordinate q11EdgeS003G003082F01LogDown = q11EdgeS003G003082F01LogY := by
  have hBridge1 : q11EdgeS003G003082F01LogDown = N3.frac (519804197071) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((519804197071 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-29951616817 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G003082F01LogDown - (1 : Rat)) = N3.frac (-29951616817) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((519804197071 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1069560010959 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G003082F01LogDown + (1 : Rat)) = N3.frac (1069560010959) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1069560010959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1069560010959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-29951616817 : Int) * 549755813888 * (1069560010959 : Int) = (-29951616817 : Int) * 549755813888 * (1069560010959 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G003082F01LogDown - (1 : Rat)) / (q11EdgeS003G003082F01LogDown + (1 : Rat))) = N3.frac (-29951616817) (1069560010959) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G003082F01LogDown = ((q11EdgeS003G003082F01LogDown - (1 : Rat)) / (q11EdgeS003G003082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G003082F01LogDown = N3.frac (-29951616817) (1069560010959) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G003082F01LogY = N3.frac (-29951616817) (1069560010959) := rfl
  have hInt23 : (1069560010959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1069560010959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-29951616817 : Int) * 1069560010959 = (-29951616817 : Int) * 1069560010959 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G003082F01LogDown = q11EdgeS003G003082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G003082F01LogH0 : Rat := ((83826890062170629695707312374698166690048942881384941980015008688812008010454121432691688347546165970388312137185827060268 : Rat) / 83804972957801071747010112948603398391377025126996502766105387737666431543051819880019691554992812321652724051729387258265)
def q11EdgeS003G003082F01LogH1 : Rat := ((24431078197438150128776458769423377526596275810763976927105090196057699377862738236778801318746227 : Rat) / 73258745298370406346896021543370172177317067119036213385628069527701437664814231888964938211659065)
def q11EdgeS003G003082F01LogH2 : Rat := ((12815114976163322028646406953750414099701285562822614158980514250257335648 : Rat) / 64039681337215084304670661519437227608469118362267775512056117817988635865)
def q11EdgeS003G003082F01LogH3 : Rat := ((1600426690909115379193660276658955311197311728255 : Rat) / 11196153494218470792180566556680370435258210581733)
def q11EdgeS003G003082F01LogH4 : Rat := ((155452082489115429333332 : Rat) / 1398171643052086466788499)
def q11EdgeS003G003082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G003082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G003082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G003082F01LogP1 : Rat := ((897099349952397211489 : Rat) / 1143958617042616200099681)
def q11EdgeS003G003082F01LogP2 : Rat := ((804787243685013638739454889774022993597121 : Rat) / 1308641317506055027657468818313290050874336301761)
def q11EdgeS003G003082F01LogP3 : Rat := ((721974113159807223096811476425532846691693777825495141898523169 : Rat) / 1497031511779053918810482996558272853184992377299766180801311845095838241)
def q11EdgeS003G003082F01LogP4 : Rat := ((647682507598121524946291477387278128980045836144747620299121234166186816562859488641 : Rat) / 1712542097883983524992374529585276752197022348237210183040656170777436205151501524677102451701121)
def q11EdgeS003G003082F01LogP5 : Rat := ((581035556541813387818859339741771783945386942959886694007303884189114386447948182945015331174812870196449 : Rat) / 1959077289922622456423613029967352170188034353618100064662203869192202295811600984208252529856974833493180562248219442401)
def q11EdgeS003G003082F01LogP6 : Rat := ((521246620072890125318165506195003050498762402444221989447820903107177135269739874887185137474341060273301527978187543229802561 : Rat) / 2241103347259479652061582374368848650446709253108793637435758438751823890576725829814425670953948067496417746248540713895875420443714258437974081)
theorem q11EdgeS003G003082F01LogH6_exact : hsum (q11EdgeS003G003082F01LogY ^ 2) 6 0 = q11EdgeS003G003082F01LogH6 := by
  have hBridge1 : q11EdgeS003G003082F01LogY = N3.frac (-29951616817) (1069560010959) := rfl
  have hInt2 : (1069560010959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1069560010959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1143958617042616200099681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-29951616817 : Int) * (-29951616817 : Int) * (1143958617042616200099681 : Int) = (897099349952397211489 : Int) * 1069560010959 * 1069560010959 := rfl
  have hBridge6 : (q11EdgeS003G003082F01LogY * q11EdgeS003G003082F01LogY) = N3.frac (897099349952397211489) (1143958617042616200099681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F01LogY ^ 2) = (q11EdgeS003G003082F01LogY * q11EdgeS003G003082F01LogY) := pow_two q11EdgeS003G003082F01LogY
  have hBridge8 : (q11EdgeS003G003082F01LogY ^ 2) = N3.frac (897099349952397211489) (1143958617042616200099681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G003082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G003082F01LogH5_exact : hsum (q11EdgeS003G003082F01LogY ^ 2) 5 1 = q11EdgeS003G003082F01LogH5 := by
  have hBridge1 : q11EdgeS003G003082F01LogY = N3.frac (-29951616817) (1069560010959) := rfl
  have hInt2 : (1069560010959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1069560010959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1143958617042616200099681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-29951616817 : Int) * (-29951616817 : Int) * (1143958617042616200099681 : Int) = (897099349952397211489 : Int) * 1069560010959 * 1069560010959 := rfl
  have hBridge6 : (q11EdgeS003G003082F01LogY * q11EdgeS003G003082F01LogY) = N3.frac (897099349952397211489) (1143958617042616200099681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F01LogY ^ 2) = (q11EdgeS003G003082F01LogY * q11EdgeS003G003082F01LogY) := pow_two q11EdgeS003G003082F01LogY
  have hBridge8 : (q11EdgeS003G003082F01LogY ^ 2) = N3.frac (897099349952397211489) (1143958617042616200099681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1143958617042616200099681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (897099349952397211489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1143958617042616200099681 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G003082F01LogY ^ 2) * q11EdgeS003G003082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G003082F01LogY ^ 2) * q11EdgeS003G003082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G003082F01LogY ^ 2) * q11EdgeS003G003082F01LogH6)) = q11EdgeS003G003082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082F01LogY ^ 2) 5 0 q11EdgeS003G003082F01LogH6 q11EdgeS003G003082F01LogH5 q11EdgeS003G003082F01LogH6_exact hBridge32
theorem q11EdgeS003G003082F01LogH4_exact : hsum (q11EdgeS003G003082F01LogY ^ 2) 4 2 = q11EdgeS003G003082F01LogH4 := by
  have hBridge1 : q11EdgeS003G003082F01LogY = N3.frac (-29951616817) (1069560010959) := rfl
  have hInt2 : (1069560010959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1069560010959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1143958617042616200099681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-29951616817 : Int) * (-29951616817 : Int) * (1143958617042616200099681 : Int) = (897099349952397211489 : Int) * 1069560010959 * 1069560010959 := rfl
  have hBridge6 : (q11EdgeS003G003082F01LogY * q11EdgeS003G003082F01LogY) = N3.frac (897099349952397211489) (1143958617042616200099681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F01LogY ^ 2) = (q11EdgeS003G003082F01LogY * q11EdgeS003G003082F01LogY) := pow_two q11EdgeS003G003082F01LogY
  have hBridge8 : (q11EdgeS003G003082F01LogY ^ 2) = N3.frac (897099349952397211489) (1143958617042616200099681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082F01LogH4 = N3.frac (155452082489115429333332) (1398171643052086466788499) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1143958617042616200099681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12583544787468778201096491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (897099349952397211489 : Int) * (1 : Int) * (12583544787468778201096491 : Int) = (897099349952397211489 : Int) * 1143958617042616200099681 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G003082F01LogY ^ 2) * q11EdgeS003G003082F01LogH5) = N3.frac (897099349952397211489) (12583544787468778201096491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12583544787468778201096491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1398171643052086466788499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12583544787468778201096491 + (897099349952397211489 : Int) * 9) * (1398171643052086466788499 : Int) = (155452082489115429333332 : Int) * 9 * 12583544787468778201096491 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G003082F01LogY ^ 2) * q11EdgeS003G003082F01LogH5)) = N3.frac (155452082489115429333332) (1398171643052086466788499) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1398171643052086466788499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1398171643052086466788499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (155452082489115429333332 : Int) * 1398171643052086466788499 = (155452082489115429333332 : Int) * 1398171643052086466788499 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G003082F01LogY ^ 2) * q11EdgeS003G003082F01LogH5)) = q11EdgeS003G003082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082F01LogY ^ 2) 4 1 q11EdgeS003G003082F01LogH5 q11EdgeS003G003082F01LogH4 q11EdgeS003G003082F01LogH5_exact hBridge32
theorem q11EdgeS003G003082F01LogH3_exact : hsum (q11EdgeS003G003082F01LogY ^ 2) 3 3 = q11EdgeS003G003082F01LogH3 := by
  have hBridge1 : q11EdgeS003G003082F01LogY = N3.frac (-29951616817) (1069560010959) := rfl
  have hInt2 : (1069560010959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1069560010959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1143958617042616200099681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-29951616817 : Int) * (-29951616817 : Int) * (1143958617042616200099681 : Int) = (897099349952397211489 : Int) * 1069560010959 * 1069560010959 := rfl
  have hBridge6 : (q11EdgeS003G003082F01LogY * q11EdgeS003G003082F01LogY) = N3.frac (897099349952397211489) (1143958617042616200099681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F01LogY ^ 2) = (q11EdgeS003G003082F01LogY * q11EdgeS003G003082F01LogY) := pow_two q11EdgeS003G003082F01LogY
  have hBridge8 : (q11EdgeS003G003082F01LogY ^ 2) = N3.frac (897099349952397211489) (1143958617042616200099681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082F01LogH3 = N3.frac (1600426690909115379193660276658955311197311728255) (11196153494218470792180566556680370435258210581733) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082F01LogH4 = N3.frac (155452082489115429333332) (1398171643052086466788499) := rfl
  have hInt19 : (1143958617042616200099681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1398171643052086466788499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1599450499174067256025795222382910062179744368819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (897099349952397211489 : Int) * (155452082489115429333332 : Int) * (1599450499174067256025795222382910062179744368819 : Int) = (139455962149731881123579182292178431081051348 : Int) * 1143958617042616200099681 * 1398171643052086466788499 := rfl
  have hBridge23 : ((q11EdgeS003G003082F01LogY ^ 2) * q11EdgeS003G003082F01LogH4) = N3.frac (139455962149731881123579182292178431081051348) (1599450499174067256025795222382910062179744368819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1599450499174067256025795222382910062179744368819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11196153494218470792180566556680370435258210581733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1599450499174067256025795222382910062179744368819 + (139455962149731881123579182292178431081051348 : Int) * 7) * (11196153494218470792180566556680370435258210581733 : Int) = (1600426690909115379193660276658955311197311728255 : Int) * 7 * 1599450499174067256025795222382910062179744368819 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G003082F01LogY ^ 2) * q11EdgeS003G003082F01LogH4)) = N3.frac (1600426690909115379193660276658955311197311728255) (11196153494218470792180566556680370435258210581733) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11196153494218470792180566556680370435258210581733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11196153494218470792180566556680370435258210581733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1600426690909115379193660276658955311197311728255 : Int) * 11196153494218470792180566556680370435258210581733 = (1600426690909115379193660276658955311197311728255 : Int) * 11196153494218470792180566556680370435258210581733 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G003082F01LogY ^ 2) * q11EdgeS003G003082F01LogH4)) = q11EdgeS003G003082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082F01LogY ^ 2) 3 2 q11EdgeS003G003082F01LogH4 q11EdgeS003G003082F01LogH3 q11EdgeS003G003082F01LogH4_exact hBridge32
theorem q11EdgeS003G003082F01LogH2_exact : hsum (q11EdgeS003G003082F01LogY ^ 2) 2 4 = q11EdgeS003G003082F01LogH2 := by
  have hBridge1 : q11EdgeS003G003082F01LogY = N3.frac (-29951616817) (1069560010959) := rfl
  have hInt2 : (1069560010959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1069560010959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1143958617042616200099681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-29951616817 : Int) * (-29951616817 : Int) * (1143958617042616200099681 : Int) = (897099349952397211489 : Int) * 1069560010959 * 1069560010959 := rfl
  have hBridge6 : (q11EdgeS003G003082F01LogY * q11EdgeS003G003082F01LogY) = N3.frac (897099349952397211489) (1143958617042616200099681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F01LogY ^ 2) = (q11EdgeS003G003082F01LogY * q11EdgeS003G003082F01LogY) := pow_two q11EdgeS003G003082F01LogY
  have hBridge8 : (q11EdgeS003G003082F01LogY ^ 2) = N3.frac (897099349952397211489) (1143958617042616200099681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082F01LogH2 = N3.frac (12815114976163322028646406953750414099701285562822614158980514250257335648) (64039681337215084304670661519437227608469118362267775512056117817988635865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082F01LogH3 = N3.frac (1600426690909115379193660276658955311197311728255) (11196153494218470792180566556680370435258210581733) := rfl
  have hInt19 : (1143958617042616200099681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11196153494218470792180566556680370435258210581733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12807936267443016860934132303887445521693823672453555102411223563597727173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (897099349952397211489 : Int) * (1600426690909115379193660276658955311197311728255 : Int) * (12807936267443016860934132303887445521693823672453555102411223563597727173 : Int) = (1435741744061033542454929972593715601492378073811811313858137331921695 : Int) * 1143958617042616200099681 * 11196153494218470792180566556680370435258210581733 := rfl
  have hBridge23 : ((q11EdgeS003G003082F01LogY ^ 2) * q11EdgeS003G003082F01LogH3) = N3.frac (1435741744061033542454929972593715601492378073811811313858137331921695) (12807936267443016860934132303887445521693823672453555102411223563597727173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12807936267443016860934132303887445521693823672453555102411223563597727173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (64039681337215084304670661519437227608469118362267775512056117817988635865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12807936267443016860934132303887445521693823672453555102411223563597727173 + (1435741744061033542454929972593715601492378073811811313858137331921695 : Int) * 5) * (64039681337215084304670661519437227608469118362267775512056117817988635865 : Int) = (12815114976163322028646406953750414099701285562822614158980514250257335648 : Int) * 5 * 12807936267443016860934132303887445521693823672453555102411223563597727173 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G003082F01LogY ^ 2) * q11EdgeS003G003082F01LogH3)) = N3.frac (12815114976163322028646406953750414099701285562822614158980514250257335648) (64039681337215084304670661519437227608469118362267775512056117817988635865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (64039681337215084304670661519437227608469118362267775512056117817988635865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (64039681337215084304670661519437227608469118362267775512056117817988635865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12815114976163322028646406953750414099701285562822614158980514250257335648 : Int) * 64039681337215084304670661519437227608469118362267775512056117817988635865 = (12815114976163322028646406953750414099701285562822614158980514250257335648 : Int) * 64039681337215084304670661519437227608469118362267775512056117817988635865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G003082F01LogY ^ 2) * q11EdgeS003G003082F01LogH3)) = q11EdgeS003G003082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082F01LogY ^ 2) 2 3 q11EdgeS003G003082F01LogH3 q11EdgeS003G003082F01LogH2 q11EdgeS003G003082F01LogH3_exact hBridge32
theorem q11EdgeS003G003082F01LogH1_exact : hsum (q11EdgeS003G003082F01LogY ^ 2) 1 5 = q11EdgeS003G003082F01LogH1 := by
  have hBridge1 : q11EdgeS003G003082F01LogY = N3.frac (-29951616817) (1069560010959) := rfl
  have hInt2 : (1069560010959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1069560010959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1143958617042616200099681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-29951616817 : Int) * (-29951616817 : Int) * (1143958617042616200099681 : Int) = (897099349952397211489 : Int) * 1069560010959 * 1069560010959 := rfl
  have hBridge6 : (q11EdgeS003G003082F01LogY * q11EdgeS003G003082F01LogY) = N3.frac (897099349952397211489) (1143958617042616200099681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F01LogY ^ 2) = (q11EdgeS003G003082F01LogY * q11EdgeS003G003082F01LogY) := pow_two q11EdgeS003G003082F01LogY
  have hBridge8 : (q11EdgeS003G003082F01LogY ^ 2) = N3.frac (897099349952397211489) (1143958617042616200099681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082F01LogH1 = N3.frac (24431078197438150128776458769423377526596275810763976927105090196057699377862738236778801318746227) (73258745298370406346896021543370172177317067119036213385628069527701437664814231888964938211659065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082F01LogH2 = N3.frac (12815114976163322028646406953750414099701285562822614158980514250257335648) (64039681337215084304670661519437227608469118362267775512056117817988635865) := rfl
  have hInt19 : (1143958617042616200099681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64039681337215084304670661519437227608469118362267775512056117817988635865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (73258745298370406346896021543370172177317067119036213385628069527701437664814231888964938211659065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (897099349952397211489 : Int) * (12815114976163322028646406953750414099701285562822614158980514250257335648 : Int) * (73258745298370406346896021543370172177317067119036213385628069527701437664814231888964938211659065 : Int) = (11496431314681346477784921633320134157253437751905798562400353490553489591327607123821914859872 : Int) * 1143958617042616200099681 * 64039681337215084304670661519437227608469118362267775512056117817988635865 := rfl
  have hBridge23 : ((q11EdgeS003G003082F01LogY ^ 2) * q11EdgeS003G003082F01LogH2) = N3.frac (11496431314681346477784921633320134157253437751905798562400353490553489591327607123821914859872) (73258745298370406346896021543370172177317067119036213385628069527701437664814231888964938211659065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (73258745298370406346896021543370172177317067119036213385628069527701437664814231888964938211659065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (73258745298370406346896021543370172177317067119036213385628069527701437664814231888964938211659065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 73258745298370406346896021543370172177317067119036213385628069527701437664814231888964938211659065 + (11496431314681346477784921633320134157253437751905798562400353490553489591327607123821914859872 : Int) * 3) * (73258745298370406346896021543370172177317067119036213385628069527701437664814231888964938211659065 : Int) = (24431078197438150128776458769423377526596275810763976927105090196057699377862738236778801318746227 : Int) * 3 * 73258745298370406346896021543370172177317067119036213385628069527701437664814231888964938211659065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G003082F01LogY ^ 2) * q11EdgeS003G003082F01LogH2)) = N3.frac (24431078197438150128776458769423377526596275810763976927105090196057699377862738236778801318746227) (73258745298370406346896021543370172177317067119036213385628069527701437664814231888964938211659065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (73258745298370406346896021543370172177317067119036213385628069527701437664814231888964938211659065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (73258745298370406346896021543370172177317067119036213385628069527701437664814231888964938211659065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (24431078197438150128776458769423377526596275810763976927105090196057699377862738236778801318746227 : Int) * 73258745298370406346896021543370172177317067119036213385628069527701437664814231888964938211659065 = (24431078197438150128776458769423377526596275810763976927105090196057699377862738236778801318746227 : Int) * 73258745298370406346896021543370172177317067119036213385628069527701437664814231888964938211659065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G003082F01LogY ^ 2) * q11EdgeS003G003082F01LogH2)) = q11EdgeS003G003082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082F01LogY ^ 2) 1 4 q11EdgeS003G003082F01LogH2 q11EdgeS003G003082F01LogH1 q11EdgeS003G003082F01LogH2_exact hBridge32
theorem q11EdgeS003G003082F01LogH0_exact : hsum (q11EdgeS003G003082F01LogY ^ 2) 0 6 = q11EdgeS003G003082F01LogH0 := by
  have hBridge1 : q11EdgeS003G003082F01LogY = N3.frac (-29951616817) (1069560010959) := rfl
  have hInt2 : (1069560010959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1069560010959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1143958617042616200099681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-29951616817 : Int) * (-29951616817 : Int) * (1143958617042616200099681 : Int) = (897099349952397211489 : Int) * 1069560010959 * 1069560010959 := rfl
  have hBridge6 : (q11EdgeS003G003082F01LogY * q11EdgeS003G003082F01LogY) = N3.frac (897099349952397211489) (1143958617042616200099681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F01LogY ^ 2) = (q11EdgeS003G003082F01LogY * q11EdgeS003G003082F01LogY) := pow_two q11EdgeS003G003082F01LogY
  have hBridge8 : (q11EdgeS003G003082F01LogY ^ 2) = N3.frac (897099349952397211489) (1143958617042616200099681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082F01LogH0 = N3.frac (83826890062170629695707312374698166690048942881384941980015008688812008010454121432691688347546165970388312137185827060268) (83804972957801071747010112948603398391377025126996502766105387737666431543051819880019691554992812321652724051729387258265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082F01LogH1 = N3.frac (24431078197438150128776458769423377526596275810763976927105090196057699377862738236778801318746227) (73258745298370406346896021543370172177317067119036213385628069527701437664814231888964938211659065) := rfl
  have hInt19 : (1143958617042616200099681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (73258745298370406346896021543370172177317067119036213385628069527701437664814231888964938211659065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (83804972957801071747010112948603398391377025126996502766105387737666431543051819880019691554992812321652724051729387258265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (897099349952397211489 : Int) * (24431078197438150128776458769423377526596275810763976927105090196057699377862738236778801318746227 : Int) * (83804972957801071747010112948603398391377025126996502766105387737666431543051819880019691554992812321652724051729387258265 : Int) = (21917104369557948697199426094768298671917754388439213909620951145576467402301552671996792553353648735588085456439802003 : Int) * 1143958617042616200099681 * 73258745298370406346896021543370172177317067119036213385628069527701437664814231888964938211659065 := rfl
  have hBridge23 : ((q11EdgeS003G003082F01LogY ^ 2) * q11EdgeS003G003082F01LogH1) = N3.frac (21917104369557948697199426094768298671917754388439213909620951145576467402301552671996792553353648735588085456439802003) (83804972957801071747010112948603398391377025126996502766105387737666431543051819880019691554992812321652724051729387258265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (83804972957801071747010112948603398391377025126996502766105387737666431543051819880019691554992812321652724051729387258265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (83804972957801071747010112948603398391377025126996502766105387737666431543051819880019691554992812321652724051729387258265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 83804972957801071747010112948603398391377025126996502766105387737666431543051819880019691554992812321652724051729387258265 + (21917104369557948697199426094768298671917754388439213909620951145576467402301552671996792553353648735588085456439802003 : Int) * 1) * (83804972957801071747010112948603398391377025126996502766105387737666431543051819880019691554992812321652724051729387258265 : Int) = (83826890062170629695707312374698166690048942881384941980015008688812008010454121432691688347546165970388312137185827060268 : Int) * 1 * 83804972957801071747010112948603398391377025126996502766105387737666431543051819880019691554992812321652724051729387258265 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G003082F01LogY ^ 2) * q11EdgeS003G003082F01LogH1)) = N3.frac (83826890062170629695707312374698166690048942881384941980015008688812008010454121432691688347546165970388312137185827060268) (83804972957801071747010112948603398391377025126996502766105387737666431543051819880019691554992812321652724051729387258265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (83804972957801071747010112948603398391377025126996502766105387737666431543051819880019691554992812321652724051729387258265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (83804972957801071747010112948603398391377025126996502766105387737666431543051819880019691554992812321652724051729387258265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (83826890062170629695707312374698166690048942881384941980015008688812008010454121432691688347546165970388312137185827060268 : Int) * 83804972957801071747010112948603398391377025126996502766105387737666431543051819880019691554992812321652724051729387258265 = (83826890062170629695707312374698166690048942881384941980015008688812008010454121432691688347546165970388312137185827060268 : Int) * 83804972957801071747010112948603398391377025126996502766105387737666431543051819880019691554992812321652724051729387258265 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G003082F01LogY ^ 2) * q11EdgeS003G003082F01LogH1)) = q11EdgeS003G003082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082F01LogY ^ 2) 0 5 q11EdgeS003G003082F01LogH1 q11EdgeS003G003082F01LogH0 q11EdgeS003G003082F01LogH1_exact hBridge32
theorem q11EdgeS003G003082F01LogP0_exact : (q11EdgeS003G003082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G003082F01LogP0 := by
  have hBridge1 : q11EdgeS003G003082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G003082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G003082F01LogP1_exact : (q11EdgeS003G003082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G003082F01LogP1 := by
  have hBridge1 : q11EdgeS003G003082F01LogP1 = N3.frac (897099349952397211489) (1143958617042616200099681) := rfl
  have hBridge2 : q11EdgeS003G003082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G003082F01LogY = N3.frac (-29951616817) (1069560010959) := rfl
  have hInt4 : (1069560010959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1069560010959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1143958617042616200099681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-29951616817 : Int) * (-29951616817 : Int) * (1143958617042616200099681 : Int) = (897099349952397211489 : Int) * 1069560010959 * 1069560010959 := rfl
  have hBridge8 : (q11EdgeS003G003082F01LogY * q11EdgeS003G003082F01LogY) = N3.frac (897099349952397211489) (1143958617042616200099681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082F01LogY ^ 2) = (q11EdgeS003G003082F01LogY * q11EdgeS003G003082F01LogY) := pow_two q11EdgeS003G003082F01LogY
  have hBridge10 : (q11EdgeS003G003082F01LogY ^ 2) = N3.frac (897099349952397211489) (1143958617042616200099681) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1143958617042616200099681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1143958617042616200099681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (897099349952397211489 : Int) * (1143958617042616200099681 : Int) = (897099349952397211489 : Int) * 1 * 1143958617042616200099681 := rfl
  have hBridge15 : (q11EdgeS003G003082F01LogP0 * (q11EdgeS003G003082F01LogY ^ 2)) = N3.frac (897099349952397211489) (1143958617042616200099681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1143958617042616200099681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1143958617042616200099681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (897099349952397211489 : Int) * 1143958617042616200099681 = (897099349952397211489 : Int) * 1143958617042616200099681 := rfl
  have hBridge19 : (q11EdgeS003G003082F01LogP0 * (q11EdgeS003G003082F01LogY ^ 2)) = q11EdgeS003G003082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082F01LogY ^ 2) 0 q11EdgeS003G003082F01LogP0 q11EdgeS003G003082F01LogP1 q11EdgeS003G003082F01LogP0_exact hBridge19
theorem q11EdgeS003G003082F01LogP2_exact : (q11EdgeS003G003082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G003082F01LogP2 := by
  have hBridge1 : q11EdgeS003G003082F01LogP2 = N3.frac (804787243685013638739454889774022993597121) (1308641317506055027657468818313290050874336301761) := rfl
  have hBridge2 : q11EdgeS003G003082F01LogP1 = N3.frac (897099349952397211489) (1143958617042616200099681) := rfl
  have hBridge3 : q11EdgeS003G003082F01LogY = N3.frac (-29951616817) (1069560010959) := rfl
  have hInt4 : (1069560010959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1069560010959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1143958617042616200099681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-29951616817 : Int) * (-29951616817 : Int) * (1143958617042616200099681 : Int) = (897099349952397211489 : Int) * 1069560010959 * 1069560010959 := rfl
  have hBridge8 : (q11EdgeS003G003082F01LogY * q11EdgeS003G003082F01LogY) = N3.frac (897099349952397211489) (1143958617042616200099681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082F01LogY ^ 2) = (q11EdgeS003G003082F01LogY * q11EdgeS003G003082F01LogY) := pow_two q11EdgeS003G003082F01LogY
  have hBridge10 : (q11EdgeS003G003082F01LogY ^ 2) = N3.frac (897099349952397211489) (1143958617042616200099681) := hBridge9.trans hBridge8
  have hInt11 : (1143958617042616200099681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1143958617042616200099681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1308641317506055027657468818313290050874336301761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (897099349952397211489 : Int) * (897099349952397211489 : Int) * (1308641317506055027657468818313290050874336301761 : Int) = (804787243685013638739454889774022993597121 : Int) * 1143958617042616200099681 * 1143958617042616200099681 := rfl
  have hBridge15 : (q11EdgeS003G003082F01LogP1 * (q11EdgeS003G003082F01LogY ^ 2)) = N3.frac (804787243685013638739454889774022993597121) (1308641317506055027657468818313290050874336301761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1308641317506055027657468818313290050874336301761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1308641317506055027657468818313290050874336301761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (804787243685013638739454889774022993597121 : Int) * 1308641317506055027657468818313290050874336301761 = (804787243685013638739454889774022993597121 : Int) * 1308641317506055027657468818313290050874336301761 := rfl
  have hBridge19 : (q11EdgeS003G003082F01LogP1 * (q11EdgeS003G003082F01LogY ^ 2)) = q11EdgeS003G003082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082F01LogY ^ 2) 1 q11EdgeS003G003082F01LogP1 q11EdgeS003G003082F01LogP2 q11EdgeS003G003082F01LogP1_exact hBridge19
theorem q11EdgeS003G003082F01LogP3_exact : (q11EdgeS003G003082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G003082F01LogP3 := by
  have hBridge1 : q11EdgeS003G003082F01LogP3 = N3.frac (721974113159807223096811476425532846691693777825495141898523169) (1497031511779053918810482996558272853184992377299766180801311845095838241) := rfl
  have hBridge2 : q11EdgeS003G003082F01LogP2 = N3.frac (804787243685013638739454889774022993597121) (1308641317506055027657468818313290050874336301761) := rfl
  have hBridge3 : q11EdgeS003G003082F01LogY = N3.frac (-29951616817) (1069560010959) := rfl
  have hInt4 : (1069560010959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1069560010959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1143958617042616200099681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-29951616817 : Int) * (-29951616817 : Int) * (1143958617042616200099681 : Int) = (897099349952397211489 : Int) * 1069560010959 * 1069560010959 := rfl
  have hBridge8 : (q11EdgeS003G003082F01LogY * q11EdgeS003G003082F01LogY) = N3.frac (897099349952397211489) (1143958617042616200099681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082F01LogY ^ 2) = (q11EdgeS003G003082F01LogY * q11EdgeS003G003082F01LogY) := pow_two q11EdgeS003G003082F01LogY
  have hBridge10 : (q11EdgeS003G003082F01LogY ^ 2) = N3.frac (897099349952397211489) (1143958617042616200099681) := hBridge9.trans hBridge8
  have hInt11 : (1308641317506055027657468818313290050874336301761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1143958617042616200099681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1497031511779053918810482996558272853184992377299766180801311845095838241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (804787243685013638739454889774022993597121 : Int) * (897099349952397211489 : Int) * (1497031511779053918810482996558272853184992377299766180801311845095838241 : Int) = (721974113159807223096811476425532846691693777825495141898523169 : Int) * 1308641317506055027657468818313290050874336301761 * 1143958617042616200099681 := rfl
  have hBridge15 : (q11EdgeS003G003082F01LogP2 * (q11EdgeS003G003082F01LogY ^ 2)) = N3.frac (721974113159807223096811476425532846691693777825495141898523169) (1497031511779053918810482996558272853184992377299766180801311845095838241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1497031511779053918810482996558272853184992377299766180801311845095838241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1497031511779053918810482996558272853184992377299766180801311845095838241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (721974113159807223096811476425532846691693777825495141898523169 : Int) * 1497031511779053918810482996558272853184992377299766180801311845095838241 = (721974113159807223096811476425532846691693777825495141898523169 : Int) * 1497031511779053918810482996558272853184992377299766180801311845095838241 := rfl
  have hBridge19 : (q11EdgeS003G003082F01LogP2 * (q11EdgeS003G003082F01LogY ^ 2)) = q11EdgeS003G003082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082F01LogY ^ 2) 2 q11EdgeS003G003082F01LogP2 q11EdgeS003G003082F01LogP3 q11EdgeS003G003082F01LogP2_exact hBridge19
theorem q11EdgeS003G003082F01LogP4_exact : (q11EdgeS003G003082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G003082F01LogP4 := by
  have hBridge1 : q11EdgeS003G003082F01LogP4 = N3.frac (647682507598121524946291477387278128980045836144747620299121234166186816562859488641) (1712542097883983524992374529585276752197022348237210183040656170777436205151501524677102451701121) := rfl
  have hBridge2 : q11EdgeS003G003082F01LogP3 = N3.frac (721974113159807223096811476425532846691693777825495141898523169) (1497031511779053918810482996558272853184992377299766180801311845095838241) := rfl
  have hBridge3 : q11EdgeS003G003082F01LogY = N3.frac (-29951616817) (1069560010959) := rfl
  have hInt4 : (1069560010959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1069560010959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1143958617042616200099681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-29951616817 : Int) * (-29951616817 : Int) * (1143958617042616200099681 : Int) = (897099349952397211489 : Int) * 1069560010959 * 1069560010959 := rfl
  have hBridge8 : (q11EdgeS003G003082F01LogY * q11EdgeS003G003082F01LogY) = N3.frac (897099349952397211489) (1143958617042616200099681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082F01LogY ^ 2) = (q11EdgeS003G003082F01LogY * q11EdgeS003G003082F01LogY) := pow_two q11EdgeS003G003082F01LogY
  have hBridge10 : (q11EdgeS003G003082F01LogY ^ 2) = N3.frac (897099349952397211489) (1143958617042616200099681) := hBridge9.trans hBridge8
  have hInt11 : (1497031511779053918810482996558272853184992377299766180801311845095838241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1143958617042616200099681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1712542097883983524992374529585276752197022348237210183040656170777436205151501524677102451701121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (721974113159807223096811476425532846691693777825495141898523169 : Int) * (897099349952397211489 : Int) * (1712542097883983524992374529585276752197022348237210183040656170777436205151501524677102451701121 : Int) = (647682507598121524946291477387278128980045836144747620299121234166186816562859488641 : Int) * 1497031511779053918810482996558272853184992377299766180801311845095838241 * 1143958617042616200099681 := rfl
  have hBridge15 : (q11EdgeS003G003082F01LogP3 * (q11EdgeS003G003082F01LogY ^ 2)) = N3.frac (647682507598121524946291477387278128980045836144747620299121234166186816562859488641) (1712542097883983524992374529585276752197022348237210183040656170777436205151501524677102451701121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1712542097883983524992374529585276752197022348237210183040656170777436205151501524677102451701121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1712542097883983524992374529585276752197022348237210183040656170777436205151501524677102451701121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (647682507598121524946291477387278128980045836144747620299121234166186816562859488641 : Int) * 1712542097883983524992374529585276752197022348237210183040656170777436205151501524677102451701121 = (647682507598121524946291477387278128980045836144747620299121234166186816562859488641 : Int) * 1712542097883983524992374529585276752197022348237210183040656170777436205151501524677102451701121 := rfl
  have hBridge19 : (q11EdgeS003G003082F01LogP3 * (q11EdgeS003G003082F01LogY ^ 2)) = q11EdgeS003G003082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082F01LogY ^ 2) 3 q11EdgeS003G003082F01LogP3 q11EdgeS003G003082F01LogP4 q11EdgeS003G003082F01LogP3_exact hBridge19
theorem q11EdgeS003G003082F01LogP5_exact : (q11EdgeS003G003082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G003082F01LogP5 := by
  have hBridge1 : q11EdgeS003G003082F01LogP5 = N3.frac (581035556541813387818859339741771783945386942959886694007303884189114386447948182945015331174812870196449) (1959077289922622456423613029967352170188034353618100064662203869192202295811600984208252529856974833493180562248219442401) := rfl
  have hBridge2 : q11EdgeS003G003082F01LogP4 = N3.frac (647682507598121524946291477387278128980045836144747620299121234166186816562859488641) (1712542097883983524992374529585276752197022348237210183040656170777436205151501524677102451701121) := rfl
  have hBridge3 : q11EdgeS003G003082F01LogY = N3.frac (-29951616817) (1069560010959) := rfl
  have hInt4 : (1069560010959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1069560010959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1143958617042616200099681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-29951616817 : Int) * (-29951616817 : Int) * (1143958617042616200099681 : Int) = (897099349952397211489 : Int) * 1069560010959 * 1069560010959 := rfl
  have hBridge8 : (q11EdgeS003G003082F01LogY * q11EdgeS003G003082F01LogY) = N3.frac (897099349952397211489) (1143958617042616200099681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082F01LogY ^ 2) = (q11EdgeS003G003082F01LogY * q11EdgeS003G003082F01LogY) := pow_two q11EdgeS003G003082F01LogY
  have hBridge10 : (q11EdgeS003G003082F01LogY ^ 2) = N3.frac (897099349952397211489) (1143958617042616200099681) := hBridge9.trans hBridge8
  have hInt11 : (1712542097883983524992374529585276752197022348237210183040656170777436205151501524677102451701121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1143958617042616200099681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1959077289922622456423613029967352170188034353618100064662203869192202295811600984208252529856974833493180562248219442401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (647682507598121524946291477387278128980045836144747620299121234166186816562859488641 : Int) * (897099349952397211489 : Int) * (1959077289922622456423613029967352170188034353618100064662203869192202295811600984208252529856974833493180562248219442401 : Int) = (581035556541813387818859339741771783945386942959886694007303884189114386447948182945015331174812870196449 : Int) * 1712542097883983524992374529585276752197022348237210183040656170777436205151501524677102451701121 * 1143958617042616200099681 := rfl
  have hBridge15 : (q11EdgeS003G003082F01LogP4 * (q11EdgeS003G003082F01LogY ^ 2)) = N3.frac (581035556541813387818859339741771783945386942959886694007303884189114386447948182945015331174812870196449) (1959077289922622456423613029967352170188034353618100064662203869192202295811600984208252529856974833493180562248219442401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1959077289922622456423613029967352170188034353618100064662203869192202295811600984208252529856974833493180562248219442401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1959077289922622456423613029967352170188034353618100064662203869192202295811600984208252529856974833493180562248219442401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (581035556541813387818859339741771783945386942959886694007303884189114386447948182945015331174812870196449 : Int) * 1959077289922622456423613029967352170188034353618100064662203869192202295811600984208252529856974833493180562248219442401 = (581035556541813387818859339741771783945386942959886694007303884189114386447948182945015331174812870196449 : Int) * 1959077289922622456423613029967352170188034353618100064662203869192202295811600984208252529856974833493180562248219442401 := rfl
  have hBridge19 : (q11EdgeS003G003082F01LogP4 * (q11EdgeS003G003082F01LogY ^ 2)) = q11EdgeS003G003082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082F01LogY ^ 2) 4 q11EdgeS003G003082F01LogP4 q11EdgeS003G003082F01LogP5 q11EdgeS003G003082F01LogP4_exact hBridge19
theorem q11EdgeS003G003082F01LogP6_exact : (q11EdgeS003G003082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G003082F01LogP6 := by
  have hBridge1 : q11EdgeS003G003082F01LogP6 = N3.frac (521246620072890125318165506195003050498762402444221989447820903107177135269739874887185137474341060273301527978187543229802561) (2241103347259479652061582374368848650446709253108793637435758438751823890576725829814425670953948067496417746248540713895875420443714258437974081) := rfl
  have hBridge2 : q11EdgeS003G003082F01LogP5 = N3.frac (581035556541813387818859339741771783945386942959886694007303884189114386447948182945015331174812870196449) (1959077289922622456423613029967352170188034353618100064662203869192202295811600984208252529856974833493180562248219442401) := rfl
  have hBridge3 : q11EdgeS003G003082F01LogY = N3.frac (-29951616817) (1069560010959) := rfl
  have hInt4 : (1069560010959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1069560010959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1143958617042616200099681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-29951616817 : Int) * (-29951616817 : Int) * (1143958617042616200099681 : Int) = (897099349952397211489 : Int) * 1069560010959 * 1069560010959 := rfl
  have hBridge8 : (q11EdgeS003G003082F01LogY * q11EdgeS003G003082F01LogY) = N3.frac (897099349952397211489) (1143958617042616200099681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082F01LogY ^ 2) = (q11EdgeS003G003082F01LogY * q11EdgeS003G003082F01LogY) := pow_two q11EdgeS003G003082F01LogY
  have hBridge10 : (q11EdgeS003G003082F01LogY ^ 2) = N3.frac (897099349952397211489) (1143958617042616200099681) := hBridge9.trans hBridge8
  have hInt11 : (1959077289922622456423613029967352170188034353618100064662203869192202295811600984208252529856974833493180562248219442401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1143958617042616200099681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2241103347259479652061582374368848650446709253108793637435758438751823890576725829814425670953948067496417746248540713895875420443714258437974081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (581035556541813387818859339741771783945386942959886694007303884189114386447948182945015331174812870196449 : Int) * (897099349952397211489 : Int) * (2241103347259479652061582374368848650446709253108793637435758438751823890576725829814425670953948067496417746248540713895875420443714258437974081 : Int) = (521246620072890125318165506195003050498762402444221989447820903107177135269739874887185137474341060273301527978187543229802561 : Int) * 1959077289922622456423613029967352170188034353618100064662203869192202295811600984208252529856974833493180562248219442401 * 1143958617042616200099681 := rfl
  have hBridge15 : (q11EdgeS003G003082F01LogP5 * (q11EdgeS003G003082F01LogY ^ 2)) = N3.frac (521246620072890125318165506195003050498762402444221989447820903107177135269739874887185137474341060273301527978187543229802561) (2241103347259479652061582374368848650446709253108793637435758438751823890576725829814425670953948067496417746248540713895875420443714258437974081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2241103347259479652061582374368848650446709253108793637435758438751823890576725829814425670953948067496417746248540713895875420443714258437974081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2241103347259479652061582374368848650446709253108793637435758438751823890576725829814425670953948067496417746248540713895875420443714258437974081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (521246620072890125318165506195003050498762402444221989447820903107177135269739874887185137474341060273301527978187543229802561 : Int) * 2241103347259479652061582374368848650446709253108793637435758438751823890576725829814425670953948067496417746248540713895875420443714258437974081 = (521246620072890125318165506195003050498762402444221989447820903107177135269739874887185137474341060273301527978187543229802561 : Int) * 2241103347259479652061582374368848650446709253108793637435758438751823890576725829814425670953948067496417746248540713895875420443714258437974081 := rfl
  have hBridge19 : (q11EdgeS003G003082F01LogP5 * (q11EdgeS003G003082F01LogY ^ 2)) = q11EdgeS003G003082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082F01LogY ^ 2) 5 q11EdgeS003G003082F01LogP5 q11EdgeS003G003082F01LogP6 q11EdgeS003G003082F01LogP5_exact hBridge19
def q11EdgeS003G003082F01LogPositive : QI := ⟨((2986896689583 : Rat) / 1099511627776), ((2986896689585 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G003082F01LogPositive_exact : logPos q11EdgeS003G003082F01LogArgument q11EdgeS003G003082F01LogK = q11EdgeS003G003082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G003082F01LogArgument q11EdgeS003G003082F01LogK q11EdgeS003G003082F01LogDown q11EdgeS003G003082F01LogUp q11EdgeS003G003082F01LogY q11EdgeS003G003082F01LogH0 q11EdgeS003G003082F01LogP6 q11EdgeS003G003082F01LogPositive
    q11EdgeS003G003082F01LogDown_exact q11EdgeS003G003082F01LogUp_exact q11EdgeS003G003082F01LogY_exact q11EdgeS003G003082F01LogH0_exact q11EdgeS003G003082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082F01LogDown = N3.frac (519804197071) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G003082F01LogUp = N3.frac (1039608394143) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G003082F01LogY = N3.frac (-29951616817) (1069560010959) := rfl
  have hBridge7 : q11EdgeS003G003082F01LogH0 = N3.frac (83826890062170629695707312374698166690048942881384941980015008688812008010454121432691688347546165970388312137185827060268) (83804972957801071747010112948603398391377025126996502766105387737666431543051819880019691554992812321652724051729387258265) := rfl
  have hBridge8 : q11EdgeS003G003082F01LogP6 = N3.frac (521246620072890125318165506195003050498762402444221989447820903107177135269739874887185137474341060273301527978187543229802561) (2241103347259479652061582374368848650446709253108793637435758438751823890576725829814425670953948067496417746248540713895875420443714258437974081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (519804197071 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 519804197070 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G003082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1069560010959 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1069560010958 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-29951616817 : Int) * 1 < (0 : Int) * 1069560010959 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29951616816 rfl
  have hBridge16 : q11EdgeS003G003082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G003082F01LogY) = N3.frac (29951616817) (1069560010959) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-29951616817) (1069560010959))
  have hInt18 : (1069560010959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (83804972957801071747010112948603398391377025126996502766105387737666431543051819880019691554992812321652724051729387258265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (89634447795164412942274081680792078587225853965931197865270352322447452738272927751178755364693912097913117769759886318852268363326135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-29951616817 : Int) * (83826890062170629695707312374698166690048942881384941980015008688812008010454121432691688347546165970388312137185827060268 : Int) * (89634447795164412942274081680792078587225853965931197865270352322447452738272927751178755364693912097913117769759886318852268363326135 : Int) = (-2510750890102920007917426730031881814732739144159161664459186812156222858877456375310368506286486685362555693828380228832376701326956 : Int) * 1069560010959 * 83804972957801071747010112948603398391377025126996502766105387737666431543051819880019691554992812321652724051729387258265 := rfl
  have hBridge22 : (q11EdgeS003G003082F01LogY * q11EdgeS003G003082F01LogH0) = N3.frac (-2510750890102920007917426730031881814732739144159161664459186812156222858877456375310368506286486685362555693828380228832376701326956) (89634447795164412942274081680792078587225853965931197865270352322447452738272927751178755364693912097913117769759886318852268363326135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (89634447795164412942274081680792078587225853965931197865270352322447452738272927751178755364693912097913117769759886318852268363326135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (89634447795164412942274081680792078587225853965931197865270352322447452738272927751178755364693912097913117769759886318852268363326135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2510750890102920007917426730031881814732739144159161664459186812156222858877456375310368506286486685362555693828380228832376701326956 : Int) * (89634447795164412942274081680792078587225853965931197865270352322447452738272927751178755364693912097913117769759886318852268363326135 : Int) = (-5021501780205840015834853460063763629465478288318323328918373624312445717754912750620737012572973370725111387656760457664753402653912 : Int) * 1 * 89634447795164412942274081680792078587225853965931197865270352322447452738272927751178755364693912097913117769759886318852268363326135 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G003082F01LogY * q11EdgeS003G003082F01LogH0)) = N3.frac (-5021501780205840015834853460063763629465478288318323328918373624312445717754912750620737012572973370725111387656760457664753402653912) (89634447795164412942274081680792078587225853965931197865270352322447452738272927751178755364693912097913117769759886318852268363326135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1069560010959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2241103347259479652061582374368848650446709253108793637435758438751823890576725829814425670953948067496417746248540713895875420443714258437974081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2396994520655100639275623551272827003279994709000528027675059268409877490686480895366655489561795623055785436370831287092230198274677754897584116296117953679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (29951616817 : Int) * (521246620072890125318165506195003050498762402444221989447820903107177135269739874887185137474341060273301527978187543229802561 : Int) * (2396994520655100639275623551272827003279994709000528027675059268409877490686480895366655489561795623055785436370831287092230198274677754897584116296117953679 : Int) = (15612179031579585643272803450939571048685032210735681243626549105509054238143024667886490341368930606875428661503278028981668881637268337 : Int) * 1069560010959 * 2241103347259479652061582374368848650446709253108793637435758438751823890576725829814425670953948067496417746248540713895875420443714258437974081 := rfl
  have hBridge32 : ((-q11EdgeS003G003082F01LogY) * q11EdgeS003G003082F01LogP6) = N3.frac (15612179031579585643272803450939571048685032210735681243626549105509054238143024667886490341368930606875428661503278028981668881637268337) (2396994520655100639275623551272827003279994709000528027675059268409877490686480895366655489561795623055785436370831287092230198274677754897584116296117953679) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1069560010959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1069560010959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1143958617042616200099681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-29951616817 : Int) * (-29951616817 : Int) * (1143958617042616200099681 : Int) = (897099349952397211489 : Int) * 1069560010959 * 1069560010959 := rfl
  have hBridge37 : (q11EdgeS003G003082F01LogY * q11EdgeS003G003082F01LogY) = N3.frac (897099349952397211489) (1143958617042616200099681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G003082F01LogY ^ 2) = (q11EdgeS003G003082F01LogY * q11EdgeS003G003082F01LogY) := pow_two q11EdgeS003G003082F01LogY
  have hBridge39 : (q11EdgeS003G003082F01LogY ^ 2) = N3.frac (897099349952397211489) (1143958617042616200099681) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1143958617042616200099681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1143958617042616200099681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1143958617042616200099681 - (897099349952397211489 : Int) * 1) * (1143958617042616200099681 : Int) = (1143061517692663802888192 : Int) * 1 * 1143958617042616200099681 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G003082F01LogY ^ 2)) = N3.frac (1143061517692663802888192) (1143958617042616200099681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2396994520655100639275623551272827003279994709000528027675059268409877490686480895366655489561795623055785436370831287092230198274677754897584116296117953679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1143958617042616200099681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2395114782879377375106824669040101578782807914910884599202814815305762604533065446123699336984114952958838113331857495531638957439572042133089981285770723328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1143061517692663802888192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (15612179031579585643272803450939571048685032210735681243626549105509054238143024667886490341368930606875428661503278028981668881637268337 : Int) * 1143958617042616200099681 * (2395114782879377375106824669040101578782807914910884599202814815305762604533065446123699336984114952958838113331857495531638957439572042133089981285770723328 : Int) = (15612179031579585643272803450939571048685032210735681243626549105509054238143024667886490341368930606875428661503278028981668881637268337 : Int) * 2396994520655100639275623551272827003279994709000528027675059268409877490686480895366655489561795623055785436370831287092230198274677754897584116296117953679 * (1143061517692663802888192 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G003082F01LogY) * q11EdgeS003G003082F01LogP6) / ((1 : Rat) - (q11EdgeS003G003082F01LogY ^ 2))) = N3.frac (15612179031579585643272803450939571048685032210735681243626549105509054238143024667886490341368930606875428661503278028981668881637268337) (2395114782879377375106824669040101578782807914910884599202814815305762604533065446123699336984114952958838113331857495531638957439572042133089981285770723328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2395114782879377375106824669040101578782807914910884599202814815305762604533065446123699336984114952958838113331857495531638957439572042133089981285770723328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1197557391439688687553412334520050789391403957455442299601407407652881302266532723061849668492057476479419056665928747765819478719786021066544990642885361664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (15612179031579585643272803450939571048685032210735681243626549105509054238143024667886490341368930606875428661503278028981668881637268337 : Int) * (1197557391439688687553412334520050789391403957455442299601407407652881302266532723061849668492057476479419056665928747765819478719786021066544990642885361664 : Int) = (15612179031579585643272803450939571048685032210735681243626549105509054238143024667886490341368930606875428661503278028981668881637268337 : Int) * 1 * 2395114782879377375106824669040101578782807914910884599202814815305762604533065446123699336984114952958838113331857495531638957439572042133089981285770723328 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G003082F01LogY) * q11EdgeS003G003082F01LogP6) / ((1 : Rat) - (q11EdgeS003G003082F01LogY ^ 2)))) = N3.frac (15612179031579585643272803450939571048685032210735681243626549105509054238143024667886490341368930606875428661503278028981668881637268337) (1197557391439688687553412334520050789391403957455442299601407407652881302266532723061849668492057476479419056665928747765819478719786021066544990642885361664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS003G003082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS003G003082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G003082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G003082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1039608394143 : Int) * 549755813888 - (519804197071 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G003082F01LogUp - q11EdgeS003G003082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1039608394142 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (519804197071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1039608394142 : Int) = (1 : Int) * 1099511627776 * (519804197071 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G003082F01LogUp - q11EdgeS003G003082F01LogDown) / q11EdgeS003G003082F01LogDown) = N3.frac (1) (1039608394142) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (89634447795164412942274081680792078587225853965931197865270352322447452738272927751178755364693912097913117769759886318852268363326135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1197557391439688687553412334520050789391403957455442299601407407652881302266532723061849668492057476479419056665928747765819478719786021066544990642885361664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (461059595704280144708063748790219553915690523620345285346541851946359301372615098378812122369442128444576336816382567889840499307117618110619821397510864240640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-5021501780205840015834853460063763629465478288318323328918373624312445717754912750620737012572973370725111387656760457664753402653912 : Int) * 1197557391439688687553412334520050789391403957455442299601407407652881302266532723061849668492057476479419056665928747765819478719786021066544990642885361664 - (15612179031579585643272803450939571048685032210735681243626549105509054238143024667886490341368930606875428661503278028981668881637268337 : Int) * 89634447795164412942274081680792078587225853965931197865270352322447452738272927751178755364693912097913117769759886318852268363326135) * (461059595704280144708063748790219553915690523620345285346541851946359301372615098378812122369442128444576336816382567889840499307117618110619821397510864240640 : Int) = (-25829484506903252616220815593171699699250642420673654988695913478034077111264609986861560923662104674039850576258055678169608557644305015928117555795681641713 : Int) * 89634447795164412942274081680792078587225853965931197865270352322447452738272927751178755364693912097913117769759886318852268363326135 * 1197557391439688687553412334520050789391403957455442299601407407652881302266532723061849668492057476479419056665928747765819478719786021066544990642885361664 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G003082F01LogY * q11EdgeS003G003082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G003082F01LogY) * q11EdgeS003G003082F01LogP6) / ((1 : Rat) - (q11EdgeS003G003082F01LogY ^ 2))))) = N3.frac (-25829484506903252616220815593171699699250642420673654988695913478034077111264609986861560923662104674039850576258055678169608557644305015928117555795681641713) (461059595704280144708063748790219553915690523620345285346541851946359301372615098378812122369442128444576336816382567889840499307117618110619821397510864240640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G003082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (461059595704280144708063748790219553915690523620345285346541851946359301372615098378812122369442128444576336816382567889840499307117618110619821397510864240640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (43970069475582136603170752409955935851639797555956390890745339579235010277997503126031124340957844585855134660375839985832261973106157122671110286475264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-25829484506903252616220815593171699699250642420673654988695913478034077111264609986861560923662104674039850576258055678169608557644305015928117555795681641713 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 461059595704280144708063748790219553915690523620345285346541851946359301372615098378812122369442128444576336816382567889840499307117618110619821397510864240640) * (43970069475582136603170752409955935851639797555956390890745339579235010277997503126031124340957844585855134660375839985832261973106157122671110286475264000000000000000000000 : Int) = (119447627146074005530029745672486290513613369421265547026399924048932828939219091363420760426120015057797871136670911662515577810986023644642935427933674996725733042161653727 : Int) * 461059595704280144708063748790219553915690523620345285346541851946359301372615098378812122369442128444576336816382567889840499307117618110619821397510864240640 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G003082F01LogY * q11EdgeS003G003082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G003082F01LogY) * q11EdgeS003G003082F01LogP6) / ((1 : Rat) - (q11EdgeS003G003082F01LogY ^ 2))))) + ((q11EdgeS003G003082F01LogK : Rat) * L2.lo)) = N3.frac (119447627146074005530029745672486290513613369421265547026399924048932828939219091363420760426120015057797871136670911662515577810986023644642935427933674996725733042161653727) (43970069475582136603170752409955935851639797555956390890745339579235010277997503126031124340957844585855134660375839985832261973106157122671110286475264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (89634447795164412942274081680792078587225853965931197865270352322447452738272927751178755364693912097913117769759886318852268363326135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1197557391439688687553412334520050789391403957455442299601407407652881302266532723061849668492057476479419056665928747765819478719786021066544990642885361664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (461059595704280144708063748790219553915690523620345285346541851946359301372615098378812122369442128444576336816382567889840499307117618110619821397510864240640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-5021501780205840015834853460063763629465478288318323328918373624312445717754912750620737012572973370725111387656760457664753402653912 : Int) * 1197557391439688687553412334520050789391403957455442299601407407652881302266532723061849668492057476479419056665928747765819478719786021066544990642885361664 + (15612179031579585643272803450939571048685032210735681243626549105509054238143024667886490341368930606875428661503278028981668881637268337 : Int) * 89634447795164412942274081680792078587225853965931197865270352322447452738272927751178755364693912097913117769759886318852268363326135) * (461059595704280144708063748790219553915690523620345285346541851946359301372615098378812122369442128444576336816382567889840499307117618110619821397510864240640 : Int) = (-25829484506903252604199437738855418753930583763450185281208438675767602553672167175619589160291975679767253013403979110875528488286780933612232516934985022223 : Int) * 89634447795164412942274081680792078587225853965931197865270352322447452738272927751178755364693912097913117769759886318852268363326135 * 1197557391439688687553412334520050789391403957455442299601407407652881302266532723061849668492057476479419056665928747765819478719786021066544990642885361664 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G003082F01LogY * q11EdgeS003G003082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G003082F01LogY) * q11EdgeS003G003082F01LogP6) / ((1 : Rat) - (q11EdgeS003G003082F01LogY ^ 2))))) = N3.frac (-25829484506903252604199437738855418753930583763450185281208438675767602553672167175619589160291975679767253013403979110875528488286780933612232516934985022223) (461059595704280144708063748790219553915690523620345285346541851946359301372615098378812122369442128444576336816382567889840499307117618110619821397510864240640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (461059595704280144708063748790219553915690523620345285346541851946359301372615098378812122369442128444576336816382567889840499307117618110619821397510864240640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1039608394142 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (461059595704280144708063748790219553915690523620345285346541851946359301372615098378812122369442128444576336816382567889840499307117618110619821397510864240640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-25829484506903252604199437738855418753930583763450185281208438675767602553672167175619589160291975679767253013403979110875528488286780933612232516934985022223 : Int) * 1039608394142 + (1 : Int) * 461059595704280144708063748790219553915690523620345285346541851946359301372615098378812122369442128444576336816382567889840499307117618110619821397510864240640) * (461059595704280144708063748790219553915690523620345285346541851946359301372615098378812122369442128444576336816382567889840499307117618110619821397510864240640 : Int) = (-25829484506459759074999149208324736277106659001828172822284391631011510317280514682089414331502042595905223682255496510423095013008786067963194339595627756303 : Int) * 461059595704280144708063748790219553915690523620345285346541851946359301372615098378812122369442128444576336816382567889840499307117618110619821397510864240640 * 1039608394142 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G003082F01LogY * q11EdgeS003G003082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G003082F01LogY) * q11EdgeS003G003082F01LogP6) / ((1 : Rat) - (q11EdgeS003G003082F01LogY ^ 2))))) + ((q11EdgeS003G003082F01LogUp - q11EdgeS003G003082F01LogDown) / q11EdgeS003G003082F01LogDown)) = N3.frac (-25829484506459759074999149208324736277106659001828172822284391631011510317280514682089414331502042595905223682255496510423095013008786067963194339595627756303) (461059595704280144708063748790219553915690523620345285346541851946359301372615098378812122369442128444576336816382567889840499307117618110619821397510864240640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G003082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (461059595704280144708063748790219553915690523620345285346541851946359301372615098378812122369442128444576336816382567889840499307117618110619821397510864240640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (43970069475582136603170752409955935851639797555956390890745339579235010277997503126031124340957844585855134660375839985832261973106157122671110286475264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-25829484506459759074999149208324736277106659001828172822284391631011510317280514682089414331502042595905223682255496510423095013008786067963194339595627756303 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 461059595704280144708063748790219553915690523620345285346541851946359301372615098378812122369442128444576336816382567889840499307117618110619821397510864240640) * (43970069475582136603170752409955935851639797555956390890745339579235010277997503126031124340957844585855134660375839985832261973106157122671110286475264000000000000000000000 : Int) = (119447627146116300370181141924895661317539478583978250767671351579364952880199073998209043182701371342096756041864271770082870872423730517537631207107385281707697085358336033 : Int) * 461059595704280144708063748790219553915690523620345285346541851946359301372615098378812122369442128444576336816382567889840499307117618110619821397510864240640 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G003082F01LogY * q11EdgeS003G003082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G003082F01LogY) * q11EdgeS003G003082F01LogP6) / ((1 : Rat) - (q11EdgeS003G003082F01LogY ^ 2))))) + ((q11EdgeS003G003082F01LogUp - q11EdgeS003G003082F01LogDown) / q11EdgeS003G003082F01LogDown)) + ((q11EdgeS003G003082F01LogK : Rat) * L2.hi)) = N3.frac (119447627146116300370181141924895661317539478583978250767671351579364952880199073998209043182701371342096756041864271770082870872423730517537631207107385281707697085358336033) (43970069475582136603170752409955935851639797555956390890745339579235010277997503126031124340957844585855134660375839985832261973106157122671110286475264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (43970069475582136603170752409955935851639797555956390890745339579235010277997503126031124340957844585855134660375839985832261973106157122671110286475264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2986896689583 : Int) * 43970069475582136603170752409955935851639797555956390890745339579235010277997503126031124340957844585855134660375839985832261973106157122671110286475264000000000000000000000 ≤ (119447627146074005530029745672486290513613369421265547026399924048932828939219091363420760426120015057797871136670911662515577810986023644642935427933674996725733042161653727 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9754476262618399469988973503445757869266525864465515502665095719619881808364152284502571287266671189241991407100413322833227565982361522149316799687295413988327101827121152 rfl
  have hInt115 : (119447627146074005530029745672486290513613369421265547026399924048932828939219091363420760426120015057797871136670911662515577810986023644642935427933674996725733042161653727 : Int) * 1099511627776 < ((2986896689583 : Int)+1) * 43970069475582136603170752409955935851639797555956390890745339579235010277997503126031124340957844585855134660375839985832261973106157122671110286475264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34215593212963737133181778906510177982373271691490875388080243859615128469633350841528553053691173396613143253275426662999034407123795600521793486787968586011672898172878847 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G003082F01LogY * q11EdgeS003G003082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G003082F01LogY) * q11EdgeS003G003082F01LogP6) / ((1 : Rat) - (q11EdgeS003G003082F01LogY ^ 2))))) + ((q11EdgeS003G003082F01LogK : Rat) * L2.lo))) = N3.frac (2986896689583) 1099511627776 := root129_rdn_cert (2986896689583 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (43970069475582136603170752409955935851639797555956390890745339579235010277997503126031124340957844585855134660375839985832261973106157122671110286475264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2986896689585 : Int)-1) * 43970069475582136603170752409955935851639797555956390890745339579235010277997503126031124340957844585855134660375839985832261973106157122671110286475264000000000000000000000 < (119447627146116300370181141924895661317539478583978250767671351579364952880199073998209043182701371342096756041864271770082870872423730517537631207107385281707697085358336033 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12288075328423678632631675634255839138140062707901560436564127168265730938644747978990872069582799614213664644981422776404424234065893595081042219164163350674867894624452607 rfl
  have hInt119 : (119447627146116300370181141924895661317539478583978250767671351579364952880199073998209043182701371342096756041864271770082870872423730517537631207107385281707697085358336033 : Int) * 1099511627776 ≤ (2986896689585 : Int) * 43970069475582136603170752409955935851639797555956390890745339579235010277997503126031124340957844585855134660375839985832261973106157122671110286475264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31681994147158457970539076775700096713499734848054830454181212410969279339352755147040252271375044971641470015394417209427837739040263527590068067311100649325132105375547392 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G003082F01LogY * q11EdgeS003G003082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G003082F01LogY) * q11EdgeS003G003082F01LogP6) / ((1 : Rat) - (q11EdgeS003G003082F01LogY ^ 2))))) + ((q11EdgeS003G003082F01LogUp - q11EdgeS003G003082F01LogDown) / q11EdgeS003G003082F01LogDown)) + ((q11EdgeS003G003082F01LogK : Rat) * L2.hi))) = N3.frac (2986896689585) 1099511627776 := root129_rup_cert (2986896689585 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G003082F01LogPositive.lo = N3.frac (2986896689583) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G003082F01LogPositive.hi = N3.frac (2986896689585) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2986896689583 : Int) * 1099511627776 = (2986896689583 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G003082F01LogY * q11EdgeS003G003082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G003082F01LogY) * q11EdgeS003G003082F01LogP6) / ((1 : Rat) - (q11EdgeS003G003082F01LogY ^ 2))))) + ((q11EdgeS003G003082F01LogK : Rat) * L2.lo))) = q11EdgeS003G003082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2986896689585 : Int) * 1099511627776 = (2986896689585 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G003082F01LogY * q11EdgeS003G003082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G003082F01LogY) * q11EdgeS003G003082F01LogP6) / ((1 : Rat) - (q11EdgeS003G003082F01LogY ^ 2))))) + ((q11EdgeS003G003082F01LogUp - q11EdgeS003G003082F01LogDown) / q11EdgeS003G003082F01LogDown)) + ((q11EdgeS003G003082F01LogK : Rat) * L2.hi))) = q11EdgeS003G003082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G003082F01LogValue : QI := ⟨((2986896689583 : Rat) / 1099511627776), ((2986896689585 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G003082F01LogValue_exact : logI q11EdgeS003G003082F01LogArgument = q11EdgeS003G003082F01LogValue := by
  refine q11LogI082_exact q11EdgeS003G003082F01LogArgument q11EdgeS003G003082F01LogK q11EdgeS003G003082F01LogPositive q11EdgeS003G003082F01LogValue q11EdgeS003G003082F01LogK_exact q11EdgeS003G003082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082F01LogArgument = N3.frac (1504163615167775865310770855046464605595961) (99427185411370758423280913475174025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (99427185411370758423280913475174025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99427185411370758423280913475174024999999 rfl
  have hInt7 : (0 : Int) * 99427185411370758423280913475174025000000 < (1504163615167775865310770855046464605595961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1504163615167775865310770855046464605595960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G003082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G003082F01LogPositive.lo = N3.frac (2986896689583) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G003082F01LogPositive.hi = N3.frac (2986896689585) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G003082F01LogValue.lo = N3.frac (2986896689583) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G003082F01LogValue.hi = N3.frac (2986896689585) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2986896689583 : Int) * 1099511627776 = (2986896689583 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G003082F01LogPositive.lo = q11EdgeS003G003082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2986896689585 : Int) * 1099511627776 = (2986896689585 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G003082F01LogPositive.hi = q11EdgeS003G003082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G003082F01AtanMagnitude : Rat := ((1224557469819542752469 : Rat) / 67989839512500000000)
def q11EdgeS003G003082F01AtanReduced : Rat := ((67989839512500000000 : Rat) / 1224557469819542752469)
def q11EdgeS003G003082F01AtanRatio : Rat := ((67989839512500000000 : Rat) / 1224557469819542752469)
def q11EdgeS003G003082F01AtanDown : Rat := ((15261762097 : Rat) / 274877906944)
def q11EdgeS003G003082F01AtanUp : Rat := ((61047048389 : Rat) / 1099511627776)
def q11EdgeS003G003082F01AtanIndex : Nat := 0
theorem q11EdgeS003G003082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G003082F01AtanArgument = q11EdgeS003G003082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G003082F01AtanArgument = N3.frac (1224557469819542752469) (67989839512500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (67989839512500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67989839512499999999 rfl
  have hInt5 : (0 : Int) * 67989839512500000000 ≤ (1224557469819542752469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1224557469819542752469 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G003082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G003082F01AtanMagnitude = N3.frac (1224557469819542752469) (67989839512500000000) := rfl
  have hInt8 : (67989839512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (67989839512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1224557469819542752469 : Int) * 67989839512500000000 = (1224557469819542752469 : Int) * 67989839512500000000 := rfl
  have hBridge11 : q11EdgeS003G003082F01AtanArgument = q11EdgeS003G003082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G003082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G003082F01AtanMagnitude = q11EdgeS003G003082F01AtanReduced := by
  have hBridge1 : q11EdgeS003G003082F01AtanMagnitude = N3.frac (1224557469819542752469) (67989839512500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (67989839512500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67989839512499999999 rfl
  have hInt5 : (1 : Int) * 67989839512500000000 < (1224557469819542752469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1156567630307042752468 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G003082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (67989839512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1224557469819542752469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1224557469819542752469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 67989839512500000000 * (1224557469819542752469 : Int) = (67989839512500000000 : Int) * 1 * (1224557469819542752469 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G003082F01AtanMagnitude) = N3.frac (67989839512500000000) (1224557469819542752469) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G003082F01AtanReduced = N3.frac (67989839512500000000) (1224557469819542752469) := rfl
  have hInt14 : (1224557469819542752469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1224557469819542752469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (67989839512500000000 : Int) * 1224557469819542752469 = (67989839512500000000 : Int) * 1224557469819542752469 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G003082F01AtanMagnitude) = q11EdgeS003G003082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G003082F01AtanIndex_exact : atIdx q11EdgeS003G003082F01AtanReduced = q11EdgeS003G003082F01AtanIndex := by
  have hBridge1 : q11EdgeS003G003082F01AtanReduced = N3.frac (67989839512500000000) (1224557469819542752469) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1224557469819542752469 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1224557469819542752468 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (67989839512500000000 : Int) * 8 < (1 : Int) * 1224557469819542752469 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 680638753719542752468 rfl
  have hBridge13 : q11EdgeS003G003082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G003082F01AtanIndex]
theorem q11EdgeS003G003082F01AtanRatio_exact : (q11EdgeS003G003082F01AtanReduced - (q11EdgeS003G003082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G003082F01AtanReduced * ((q11EdgeS003G003082F01AtanIndex : Rat) / 4)) = q11EdgeS003G003082F01AtanRatio := by
  have hBridge1 : q11EdgeS003G003082F01AtanReduced = N3.frac (67989839512500000000) (1224557469819542752469) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G003082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G003082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G003082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G003082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1224557469819542752469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1224557469819542752469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((67989839512500000000 : Int) * 1 - (0 : Int) * 1224557469819542752469) * (1224557469819542752469 : Int) = (67989839512500000000 : Int) * 1224557469819542752469 * 1 := rfl
  have hBridge16 : (q11EdgeS003G003082F01AtanReduced - ((q11EdgeS003G003082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (67989839512500000000) (1224557469819542752469) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1224557469819542752469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (67989839512500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1224557469819542752469 * 1 := rfl
  have hBridge22 : (q11EdgeS003G003082F01AtanReduced * ((q11EdgeS003G003082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G003082F01AtanReduced * ((q11EdgeS003G003082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1224557469819542752469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1224557469819542752469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (67989839512500000000 : Int) * 1 * (1224557469819542752469 : Int) = (67989839512500000000 : Int) * 1224557469819542752469 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G003082F01AtanReduced - ((q11EdgeS003G003082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G003082F01AtanReduced * ((q11EdgeS003G003082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (67989839512500000000) (1224557469819542752469) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G003082F01AtanRatio = N3.frac (67989839512500000000) (1224557469819542752469) := rfl
  have hInt35 : (1224557469819542752469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1224557469819542752469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (67989839512500000000 : Int) * 1224557469819542752469 = (67989839512500000000 : Int) * 1224557469819542752469 := rfl
  have hBridge38 : ((q11EdgeS003G003082F01AtanReduced - ((q11EdgeS003G003082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G003082F01AtanReduced * ((q11EdgeS003G003082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G003082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G003082F01AtanDown_exact : rdn q11EdgeS003G003082F01AtanRatio = q11EdgeS003G003082F01AtanDown := by
  have hBridge1 : q11EdgeS003G003082F01AtanRatio = N3.frac (67989839512500000000) (1224557469819542752469) := rfl
  have hInt2 : 0 < (1224557469819542752469 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (61047048388 : Int) * 1224557469819542752469 ≤ (67989839512500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 657401261190250530028 rfl
  have hInt4 : (67989839512500000000 : Int) * 1099511627776 < ((61047048388 : Int)+1) * 1224557469819542752469 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 567156208629292222440 rfl
  have hBridge5 : (rdn q11EdgeS003G003082F01AtanRatio) = N3.frac (61047048388) 1099511627776 := root129_rdn_cert (61047048388 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G003082F01AtanDown = N3.frac (15261762097) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (61047048388 : Int) * 274877906944 = (15261762097 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G003082F01AtanRatio) = q11EdgeS003G003082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G003082F01AtanUp_exact : rup q11EdgeS003G003082F01AtanRatio = q11EdgeS003G003082F01AtanUp := by
  have hBridge1 : q11EdgeS003G003082F01AtanRatio = N3.frac (67989839512500000000) (1224557469819542752469) := rfl
  have hInt2 : 0 < (1224557469819542752469 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((61047048389 : Int)-1) * 1224557469819542752469 < (67989839512500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 657401261190250530027 rfl
  have hInt4 : (67989839512500000000 : Int) * 1099511627776 ≤ (61047048389 : Int) * 1224557469819542752469 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 567156208629292222441 rfl
  have hBridge5 : (rup q11EdgeS003G003082F01AtanRatio) = N3.frac (61047048389) 1099511627776 := root129_rup_cert (61047048389 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G003082F01AtanUp = N3.frac (61047048389) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (61047048389 : Int) * 1099511627776 = (61047048389 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G003082F01AtanRatio) = q11EdgeS003G003082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G003082F01AtanH0 : Rat := ((8524244957574938886532222346096645012023678452160190048308146543926165778389713363387329545874973165522032313372114213 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS003G003082F01AtanH1 : Rat := ((37574950161785306847408960575222969754339005793261074948140571679241527931390071507728791772603 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS003G003082F01AtanH2 : Rat := ((298275238573395817788283045759765989936623884402144526531739449734314853 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS003G003082F01AtanH3 : Rat := ((563838377972033680624146644184656898295574245759 : Rat) / (693 * 2 ^ 152))
def q11EdgeS003G003082F01AtanH4 : Rat := ((829040208544308725073815 : Rat) / (99 * 2 ^ 76))
def q11EdgeS003G003082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G003082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G003082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G003082F01AtanP1 : Rat := ((232921382305425837409 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G003082F01AtanP2 : Rat := ((54252370335070340388908100632988903833281 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G003082F01AtanP3 : Rat := ((12636537091790462391606940904631781642487187038226819549008929 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G003082F01AtanP4 : Rat := ((2943319686973620277882105351415035600264283437188560193523013328258661855843224961 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G003082F01AtanP5 : Rat := ((685562090056668912823837733785711055524653934753935385382212562964196616630158734331699125532596366049 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G003082F01AtanP6 : Rat := ((159682069672196156942788182461394169644114740446751183769075111822022102041800646199100973805098595017937217944506121727041 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G003082F01AtanH6_exact : hsum (-q11EdgeS003G003082F01AtanDown ^ 2) 6 0 = q11EdgeS003G003082F01AtanH6 := by
  have hBridge1 : q11EdgeS003G003082F01AtanDown = N3.frac (15261762097) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15261762097 : Int) * (15261762097 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (232921382305425837409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G003082F01AtanDown * q11EdgeS003G003082F01AtanDown) = N3.frac (232921382305425837409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F01AtanDown ^ 2) = (q11EdgeS003G003082F01AtanDown * q11EdgeS003G003082F01AtanDown) := pow_two q11EdgeS003G003082F01AtanDown
  have hBridge8 : (q11EdgeS003G003082F01AtanDown ^ 2) = N3.frac (232921382305425837409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082F01AtanDown ^ 2)) = N3.frac (-232921382305425837409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (232921382305425837409) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G003082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G003082F01AtanH5_exact : hsum (-q11EdgeS003G003082F01AtanDown ^ 2) 5 1 = q11EdgeS003G003082F01AtanH5 := by
  have hBridge1 : q11EdgeS003G003082F01AtanDown = N3.frac (15261762097) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15261762097 : Int) * (15261762097 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (232921382305425837409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G003082F01AtanDown * q11EdgeS003G003082F01AtanDown) = N3.frac (232921382305425837409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F01AtanDown ^ 2) = (q11EdgeS003G003082F01AtanDown * q11EdgeS003G003082F01AtanDown) := pow_two q11EdgeS003G003082F01AtanDown
  have hBridge8 : (q11EdgeS003G003082F01AtanDown ^ 2) = N3.frac (232921382305425837409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082F01AtanDown ^ 2)) = N3.frac (-232921382305425837409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (232921382305425837409) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-232921382305425837409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G003082F01AtanDown ^ 2)) * q11EdgeS003G003082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G003082F01AtanDown ^ 2)) * q11EdgeS003G003082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G003082F01AtanDown ^ 2)) * q11EdgeS003G003082F01AtanH6)) = q11EdgeS003G003082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082F01AtanDown ^ 2) 5 0 q11EdgeS003G003082F01AtanH6 q11EdgeS003G003082F01AtanH5 q11EdgeS003G003082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0d8e5add80336a9e : q11EdgeS003G003082F01AtanH4 = N3.frac (829040208544308725073815) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G003082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082F01AtanH4_exact : hsum (-q11EdgeS003G003082F01AtanDown ^ 2) 4 2 = q11EdgeS003G003082F01AtanH4 := by
  have hBridge1 : q11EdgeS003G003082F01AtanDown = N3.frac (15261762097) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15261762097 : Int) * (15261762097 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (232921382305425837409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G003082F01AtanDown * q11EdgeS003G003082F01AtanDown) = N3.frac (232921382305425837409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F01AtanDown ^ 2) = (q11EdgeS003G003082F01AtanDown * q11EdgeS003G003082F01AtanDown) := pow_two q11EdgeS003G003082F01AtanDown
  have hBridge8 : (q11EdgeS003G003082F01AtanDown ^ 2) = N3.frac (232921382305425837409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082F01AtanDown ^ 2)) = N3.frac (-232921382305425837409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (232921382305425837409) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082F01AtanH4 = N3.frac (829040208544308725073815) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_0d8e5add80336a9e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-232921382305425837409 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-232921382305425837409 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G003082F01AtanDown ^ 2)) * q11EdgeS003G003082F01AtanH5) = N3.frac (-232921382305425837409) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-232921382305425837409 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (829040208544308725073815 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G003082F01AtanDown ^ 2)) * q11EdgeS003G003082F01AtanH5)) = N3.frac (829040208544308725073815) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (829040208544308725073815 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (829040208544308725073815 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G003082F01AtanDown ^ 2)) * q11EdgeS003G003082F01AtanH5)) = q11EdgeS003G003082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082F01AtanDown ^ 2) 4 1 q11EdgeS003G003082F01AtanH5 q11EdgeS003G003082F01AtanH4 q11EdgeS003G003082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1f798a2b3724f50b : q11EdgeS003G003082F01AtanH3 = N3.frac (563838377972033680624146644184656898295574245759) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G003082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082F01AtanH3_exact : hsum (-q11EdgeS003G003082F01AtanDown ^ 2) 3 3 = q11EdgeS003G003082F01AtanH3 := by
  have hBridge1 : q11EdgeS003G003082F01AtanDown = N3.frac (15261762097) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15261762097 : Int) * (15261762097 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (232921382305425837409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G003082F01AtanDown * q11EdgeS003G003082F01AtanDown) = N3.frac (232921382305425837409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F01AtanDown ^ 2) = (q11EdgeS003G003082F01AtanDown * q11EdgeS003G003082F01AtanDown) := pow_two q11EdgeS003G003082F01AtanDown
  have hBridge8 : (q11EdgeS003G003082F01AtanDown ^ 2) = N3.frac (232921382305425837409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082F01AtanDown ^ 2)) = N3.frac (-232921382305425837409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (232921382305425837409) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082F01AtanH3 = N3.frac (563838377972033680624146644184656898295574245759) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_1f798a2b3724f50b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082F01AtanH4 = N3.frac (829040208544308725073815) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_0d8e5add80336a9e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-232921382305425837409 : Int) * (829040208544308725073815 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-193101191360918896419228531049025101713345335 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G003082F01AtanDown ^ 2)) * q11EdgeS003G003082F01AtanH4) = N3.frac (-193101191360918896419228531049025101713345335) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-193101191360918896419228531049025101713345335 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (563838377972033680624146644184656898295574245759 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G003082F01AtanDown ^ 2)) * q11EdgeS003G003082F01AtanH4)) = N3.frac (563838377972033680624146644184656898295574245759) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (563838377972033680624146644184656898295574245759 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (563838377972033680624146644184656898295574245759 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G003082F01AtanDown ^ 2)) * q11EdgeS003G003082F01AtanH4)) = q11EdgeS003G003082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082F01AtanDown ^ 2) 3 2 q11EdgeS003G003082F01AtanH4 q11EdgeS003G003082F01AtanH3 q11EdgeS003G003082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e4af3cca8eead197 : q11EdgeS003G003082F01AtanH2 = N3.frac (298275238573395817788283045759765989936623884402144526531739449734314853) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G003082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082F01AtanH2_exact : hsum (-q11EdgeS003G003082F01AtanDown ^ 2) 2 4 = q11EdgeS003G003082F01AtanH2 := by
  have hBridge1 : q11EdgeS003G003082F01AtanDown = N3.frac (15261762097) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15261762097 : Int) * (15261762097 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (232921382305425837409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G003082F01AtanDown * q11EdgeS003G003082F01AtanDown) = N3.frac (232921382305425837409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F01AtanDown ^ 2) = (q11EdgeS003G003082F01AtanDown * q11EdgeS003G003082F01AtanDown) := pow_two q11EdgeS003G003082F01AtanDown
  have hBridge8 : (q11EdgeS003G003082F01AtanDown ^ 2) = N3.frac (232921382305425837409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082F01AtanDown ^ 2)) = N3.frac (-232921382305425837409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (232921382305425837409) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082F01AtanH2 = N3.frac (298275238573395817788283045759765989936623884402144526531739449734314853) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e4af3cca8eead197
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082F01AtanH3 = N3.frac (563838377972033680624146644184656898295574245759) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_1f798a2b3724f50b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-232921382305425837409 : Int) * (563838377972033680624146644184656898295574245759 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-131330014394095250996963505021534994532954590997068227747476141798431 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G003082F01AtanDown ^ 2)) * q11EdgeS003G003082F01AtanH3) = N3.frac (-131330014394095250996963505021534994532954590997068227747476141798431) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-131330014394095250996963505021534994532954590997068227747476141798431 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298275238573395817788283045759765989936623884402144526531739449734314853 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G003082F01AtanDown ^ 2)) * q11EdgeS003G003082F01AtanH3)) = N3.frac (298275238573395817788283045759765989936623884402144526531739449734314853) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298275238573395817788283045759765989936623884402144526531739449734314853 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298275238573395817788283045759765989936623884402144526531739449734314853 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G003082F01AtanDown ^ 2)) * q11EdgeS003G003082F01AtanH3)) = q11EdgeS003G003082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082F01AtanDown ^ 2) 2 3 q11EdgeS003G003082F01AtanH3 q11EdgeS003G003082F01AtanH2 q11EdgeS003G003082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c50823bac4ebbfa9 : q11EdgeS003G003082F01AtanH1 = N3.frac (37574950161785306847408960575222969754339005793261074948140571679241527931390071507728791772603) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G003082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082F01AtanH1_exact : hsum (-q11EdgeS003G003082F01AtanDown ^ 2) 1 5 = q11EdgeS003G003082F01AtanH1 := by
  have hBridge1 : q11EdgeS003G003082F01AtanDown = N3.frac (15261762097) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15261762097 : Int) * (15261762097 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (232921382305425837409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G003082F01AtanDown * q11EdgeS003G003082F01AtanDown) = N3.frac (232921382305425837409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F01AtanDown ^ 2) = (q11EdgeS003G003082F01AtanDown * q11EdgeS003G003082F01AtanDown) := pow_two q11EdgeS003G003082F01AtanDown
  have hBridge8 : (q11EdgeS003G003082F01AtanDown ^ 2) = N3.frac (232921382305425837409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082F01AtanDown ^ 2)) = N3.frac (-232921382305425837409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (232921382305425837409) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082F01AtanH1 = N3.frac (37574950161785306847408960575222969754339005793261074948140571679241527931390071507728791772603) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c50823bac4ebbfa9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082F01AtanH2 = N3.frac (298275238573395817788283045759765989936623884402144526531739449734314853) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e4af3cca8eead197
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-232921382305425837409 : Int) * (298275238573395817788283045759765989936623884402144526531739449734314853 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-69474680875996026831915746582338661892130121685426963615303824827438488236390822540391735877 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G003082F01AtanDown ^ 2)) * q11EdgeS003G003082F01AtanH2) = N3.frac (-69474680875996026831915746582338661892130121685426963615303824827438488236390822540391735877) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-69474680875996026831915746582338661892130121685426963615303824827438488236390822540391735877 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37574950161785306847408960575222969754339005793261074948140571679241527931390071507728791772603 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G003082F01AtanDown ^ 2)) * q11EdgeS003G003082F01AtanH2)) = N3.frac (37574950161785306847408960575222969754339005793261074948140571679241527931390071507728791772603) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37574950161785306847408960575222969754339005793261074948140571679241527931390071507728791772603 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37574950161785306847408960575222969754339005793261074948140571679241527931390071507728791772603 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G003082F01AtanDown ^ 2)) * q11EdgeS003G003082F01AtanH2)) = q11EdgeS003G003082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082F01AtanDown ^ 2) 1 4 q11EdgeS003G003082F01AtanH2 q11EdgeS003G003082F01AtanH1 q11EdgeS003G003082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_22378275c4584911 : q11EdgeS003G003082F01AtanH0 = N3.frac (8524244957574938886532222346096645012023678452160190048308146543926165778389713363387329545874973165522032313372114213) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G003082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082F01AtanH0_exact : hsum (-q11EdgeS003G003082F01AtanDown ^ 2) 0 6 = q11EdgeS003G003082F01AtanH0 := by
  have hBridge1 : q11EdgeS003G003082F01AtanDown = N3.frac (15261762097) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15261762097 : Int) * (15261762097 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (232921382305425837409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G003082F01AtanDown * q11EdgeS003G003082F01AtanDown) = N3.frac (232921382305425837409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F01AtanDown ^ 2) = (q11EdgeS003G003082F01AtanDown * q11EdgeS003G003082F01AtanDown) := pow_two q11EdgeS003G003082F01AtanDown
  have hBridge8 : (q11EdgeS003G003082F01AtanDown ^ 2) = N3.frac (232921382305425837409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082F01AtanDown ^ 2)) = N3.frac (-232921382305425837409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (232921382305425837409) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082F01AtanH0 = N3.frac (8524244957574938886532222346096645012023678452160190048308146543926165778389713363387329545874973165522032313372114213) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_22378275c4584911
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082F01AtanH1 = N3.frac (37574950161785306847408960575222969754339005793261074948140571679241527931390071507728791772603) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c50823bac4ebbfa9
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-232921382305425837409 : Int) * (37574950161785306847408960575222969754339005793261074948140571679241527931390071507728791772603 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-8752009331740517876957275590706352638902583599983245719405746430798342750151309647072489948541377940153060778705627 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G003082F01AtanDown ^ 2)) * q11EdgeS003G003082F01AtanH1) = N3.frac (-8752009331740517876957275590706352638902583599983245719405746430798342750151309647072489948541377940153060778705627) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-8752009331740517876957275590706352638902583599983245719405746430798342750151309647072489948541377940153060778705627 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8524244957574938886532222346096645012023678452160190048308146543926165778389713363387329545874973165522032313372114213 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G003082F01AtanDown ^ 2)) * q11EdgeS003G003082F01AtanH1)) = N3.frac (8524244957574938886532222346096645012023678452160190048308146543926165778389713363387329545874973165522032313372114213) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8524244957574938886532222346096645012023678452160190048308146543926165778389713363387329545874973165522032313372114213 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8524244957574938886532222346096645012023678452160190048308146543926165778389713363387329545874973165522032313372114213 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G003082F01AtanDown ^ 2)) * q11EdgeS003G003082F01AtanH1)) = q11EdgeS003G003082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082F01AtanDown ^ 2) 0 5 q11EdgeS003G003082F01AtanH1 q11EdgeS003G003082F01AtanH0 q11EdgeS003G003082F01AtanH1_exact hBridge33
theorem q11EdgeS003G003082F01AtanP0_exact : (q11EdgeS003G003082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G003082F01AtanP0 := by
  have hBridge1 : q11EdgeS003G003082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G003082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5b6b09f78d37497f : q11EdgeS003G003082F01AtanP1 = N3.frac (232921382305425837409) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G003082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082F01AtanP1_exact : (q11EdgeS003G003082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G003082F01AtanP1 := by
  have hBridge1 : q11EdgeS003G003082F01AtanP1 = N3.frac (232921382305425837409) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_5b6b09f78d37497f
  have hBridge2 : q11EdgeS003G003082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G003082F01AtanDown = N3.frac (15261762097) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15261762097 : Int) * (15261762097 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (232921382305425837409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G003082F01AtanDown * q11EdgeS003G003082F01AtanDown) = N3.frac (232921382305425837409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082F01AtanDown ^ 2) = (q11EdgeS003G003082F01AtanDown * q11EdgeS003G003082F01AtanDown) := pow_two q11EdgeS003G003082F01AtanDown
  have hBridge10 : (q11EdgeS003G003082F01AtanDown ^ 2) = N3.frac (232921382305425837409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (232921382305425837409 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (232921382305425837409 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082F01AtanP0 * (q11EdgeS003G003082F01AtanDown ^ 2)) = N3.frac (232921382305425837409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (232921382305425837409 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (232921382305425837409 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082F01AtanP0 * (q11EdgeS003G003082F01AtanDown ^ 2)) = q11EdgeS003G003082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082F01AtanDown ^ 2) 0 q11EdgeS003G003082F01AtanP0 q11EdgeS003G003082F01AtanP1 q11EdgeS003G003082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ae5624594499c63e : q11EdgeS003G003082F01AtanP2 = N3.frac (54252370335070340388908100632988903833281) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G003082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082F01AtanP2_exact : (q11EdgeS003G003082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G003082F01AtanP2 := by
  have hBridge1 : q11EdgeS003G003082F01AtanP2 = N3.frac (54252370335070340388908100632988903833281) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ae5624594499c63e
  have hBridge2 : q11EdgeS003G003082F01AtanP1 = N3.frac (232921382305425837409) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_5b6b09f78d37497f
  have hBridge3 : q11EdgeS003G003082F01AtanDown = N3.frac (15261762097) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15261762097 : Int) * (15261762097 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (232921382305425837409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G003082F01AtanDown * q11EdgeS003G003082F01AtanDown) = N3.frac (232921382305425837409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082F01AtanDown ^ 2) = (q11EdgeS003G003082F01AtanDown * q11EdgeS003G003082F01AtanDown) := pow_two q11EdgeS003G003082F01AtanDown
  have hBridge10 : (q11EdgeS003G003082F01AtanDown ^ 2) = N3.frac (232921382305425837409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (232921382305425837409 : Int) * (232921382305425837409 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (54252370335070340388908100632988903833281 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082F01AtanP1 * (q11EdgeS003G003082F01AtanDown ^ 2)) = N3.frac (54252370335070340388908100632988903833281) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (54252370335070340388908100632988903833281 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (54252370335070340388908100632988903833281 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082F01AtanP1 * (q11EdgeS003G003082F01AtanDown ^ 2)) = q11EdgeS003G003082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082F01AtanDown ^ 2) 1 q11EdgeS003G003082F01AtanP1 q11EdgeS003G003082F01AtanP2 q11EdgeS003G003082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f7938878a2ad8ff5 : q11EdgeS003G003082F01AtanP3 = N3.frac (12636537091790462391606940904631781642487187038226819549008929) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G003082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082F01AtanP3_exact : (q11EdgeS003G003082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G003082F01AtanP3 := by
  have hBridge1 : q11EdgeS003G003082F01AtanP3 = N3.frac (12636537091790462391606940904631781642487187038226819549008929) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f7938878a2ad8ff5
  have hBridge2 : q11EdgeS003G003082F01AtanP2 = N3.frac (54252370335070340388908100632988903833281) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ae5624594499c63e
  have hBridge3 : q11EdgeS003G003082F01AtanDown = N3.frac (15261762097) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15261762097 : Int) * (15261762097 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (232921382305425837409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G003082F01AtanDown * q11EdgeS003G003082F01AtanDown) = N3.frac (232921382305425837409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082F01AtanDown ^ 2) = (q11EdgeS003G003082F01AtanDown * q11EdgeS003G003082F01AtanDown) := pow_two q11EdgeS003G003082F01AtanDown
  have hBridge10 : (q11EdgeS003G003082F01AtanDown ^ 2) = N3.frac (232921382305425837409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (54252370335070340388908100632988903833281 : Int) * (232921382305425837409 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (12636537091790462391606940904631781642487187038226819549008929 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082F01AtanP2 * (q11EdgeS003G003082F01AtanDown ^ 2)) = N3.frac (12636537091790462391606940904631781642487187038226819549008929) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12636537091790462391606940904631781642487187038226819549008929 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (12636537091790462391606940904631781642487187038226819549008929 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082F01AtanP2 * (q11EdgeS003G003082F01AtanDown ^ 2)) = q11EdgeS003G003082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082F01AtanDown ^ 2) 2 q11EdgeS003G003082F01AtanP2 q11EdgeS003G003082F01AtanP3 q11EdgeS003G003082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_17196fce80d242d9 : q11EdgeS003G003082F01AtanP4 = N3.frac (2943319686973620277882105351415035600264283437188560193523013328258661855843224961) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G003082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082F01AtanP4_exact : (q11EdgeS003G003082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G003082F01AtanP4 := by
  have hBridge1 : q11EdgeS003G003082F01AtanP4 = N3.frac (2943319686973620277882105351415035600264283437188560193523013328258661855843224961) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_17196fce80d242d9
  have hBridge2 : q11EdgeS003G003082F01AtanP3 = N3.frac (12636537091790462391606940904631781642487187038226819549008929) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f7938878a2ad8ff5
  have hBridge3 : q11EdgeS003G003082F01AtanDown = N3.frac (15261762097) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15261762097 : Int) * (15261762097 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (232921382305425837409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G003082F01AtanDown * q11EdgeS003G003082F01AtanDown) = N3.frac (232921382305425837409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082F01AtanDown ^ 2) = (q11EdgeS003G003082F01AtanDown * q11EdgeS003G003082F01AtanDown) := pow_two q11EdgeS003G003082F01AtanDown
  have hBridge10 : (q11EdgeS003G003082F01AtanDown ^ 2) = N3.frac (232921382305425837409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12636537091790462391606940904631781642487187038226819549008929 : Int) * (232921382305425837409 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (2943319686973620277882105351415035600264283437188560193523013328258661855843224961 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082F01AtanP3 * (q11EdgeS003G003082F01AtanDown ^ 2)) = N3.frac (2943319686973620277882105351415035600264283437188560193523013328258661855843224961) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2943319686973620277882105351415035600264283437188560193523013328258661855843224961 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (2943319686973620277882105351415035600264283437188560193523013328258661855843224961 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082F01AtanP3 * (q11EdgeS003G003082F01AtanDown ^ 2)) = q11EdgeS003G003082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082F01AtanDown ^ 2) 3 q11EdgeS003G003082F01AtanP3 q11EdgeS003G003082F01AtanP4 q11EdgeS003G003082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3762668924b28796 : q11EdgeS003G003082F01AtanP5 = N3.frac (685562090056668912823837733785711055524653934753935385382212562964196616630158734331699125532596366049) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G003082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082F01AtanP5_exact : (q11EdgeS003G003082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G003082F01AtanP5 := by
  have hBridge1 : q11EdgeS003G003082F01AtanP5 = N3.frac (685562090056668912823837733785711055524653934753935385382212562964196616630158734331699125532596366049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_3762668924b28796
  have hBridge2 : q11EdgeS003G003082F01AtanP4 = N3.frac (2943319686973620277882105351415035600264283437188560193523013328258661855843224961) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_17196fce80d242d9
  have hBridge3 : q11EdgeS003G003082F01AtanDown = N3.frac (15261762097) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15261762097 : Int) * (15261762097 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (232921382305425837409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G003082F01AtanDown * q11EdgeS003G003082F01AtanDown) = N3.frac (232921382305425837409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082F01AtanDown ^ 2) = (q11EdgeS003G003082F01AtanDown * q11EdgeS003G003082F01AtanDown) := pow_two q11EdgeS003G003082F01AtanDown
  have hBridge10 : (q11EdgeS003G003082F01AtanDown ^ 2) = N3.frac (232921382305425837409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2943319686973620277882105351415035600264283437188560193523013328258661855843224961 : Int) * (232921382305425837409 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (685562090056668912823837733785711055524653934753935385382212562964196616630158734331699125532596366049 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082F01AtanP4 * (q11EdgeS003G003082F01AtanDown ^ 2)) = N3.frac (685562090056668912823837733785711055524653934753935385382212562964196616630158734331699125532596366049) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (685562090056668912823837733785711055524653934753935385382212562964196616630158734331699125532596366049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (685562090056668912823837733785711055524653934753935385382212562964196616630158734331699125532596366049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082F01AtanP4 * (q11EdgeS003G003082F01AtanDown ^ 2)) = q11EdgeS003G003082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082F01AtanDown ^ 2) 4 q11EdgeS003G003082F01AtanP4 q11EdgeS003G003082F01AtanP5 q11EdgeS003G003082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a98d856cfc3fc171 : q11EdgeS003G003082F01AtanP6 = N3.frac (159682069672196156942788182461394169644114740446751183769075111822022102041800646199100973805098595017937217944506121727041) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G003082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082F01AtanP6_exact : (q11EdgeS003G003082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G003082F01AtanP6 := by
  have hBridge1 : q11EdgeS003G003082F01AtanP6 = N3.frac (159682069672196156942788182461394169644114740446751183769075111822022102041800646199100973805098595017937217944506121727041) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_a98d856cfc3fc171
  have hBridge2 : q11EdgeS003G003082F01AtanP5 = N3.frac (685562090056668912823837733785711055524653934753935385382212562964196616630158734331699125532596366049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_3762668924b28796
  have hBridge3 : q11EdgeS003G003082F01AtanDown = N3.frac (15261762097) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15261762097 : Int) * (15261762097 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (232921382305425837409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G003082F01AtanDown * q11EdgeS003G003082F01AtanDown) = N3.frac (232921382305425837409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082F01AtanDown ^ 2) = (q11EdgeS003G003082F01AtanDown * q11EdgeS003G003082F01AtanDown) := pow_two q11EdgeS003G003082F01AtanDown
  have hBridge10 : (q11EdgeS003G003082F01AtanDown ^ 2) = N3.frac (232921382305425837409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (685562090056668912823837733785711055524653934753935385382212562964196616630158734331699125532596366049 : Int) * (232921382305425837409 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (159682069672196156942788182461394169644114740446751183769075111822022102041800646199100973805098595017937217944506121727041 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082F01AtanP5 * (q11EdgeS003G003082F01AtanDown ^ 2)) = N3.frac (159682069672196156942788182461394169644114740446751183769075111822022102041800646199100973805098595017937217944506121727041) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (159682069672196156942788182461394169644114740446751183769075111822022102041800646199100973805098595017937217944506121727041 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (159682069672196156942788182461394169644114740446751183769075111822022102041800646199100973805098595017937217944506121727041 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082F01AtanP5 * (q11EdgeS003G003082F01AtanDown ^ 2)) = q11EdgeS003G003082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082F01AtanDown ^ 2) 5 q11EdgeS003G003082F01AtanP5 q11EdgeS003G003082F01AtanP6 q11EdgeS003G003082F01AtanP5_exact hBridge19
def q11EdgeS003G003082F01AtanSeries : QI := ⟨((127786102282420830541727607121325683226872856488178624730326415396480742647650267095873152778502080822990024496406075021331545700082031840008630695902343 : Rat) / (45045 * 2 ^ 494)), ((127786102284516236251841152674853620701218025480738179411999262229800083343756494981808046369789214194687976640784053433081185240189081322833751706682233 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS003G003082F01AtanShifted : QI := ⟨((127786102282420830541727607121325683226872856488178624730326415396480742647650267095873152778502080822990024496406075021331545700082031840008630695902343 : Rat) / (45045 * 2 ^ 494)), ((127786102284516236251841152674853620701218025480738179411999262229800083343756494981808046369789214194687976640784053433081185240189081322833751706682233 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS003G003082F01AtanPositive : QI := ⟨((66588943969725349599007324131567285312538258584902293114814123655563284816696226849332554492155421914579492138316736079569189637668496295633816006946112671326055883563 : Rat) / (859165191650390625 * 2 ^ 494)), ((66588943969765316291390767342612907110288198582394072298763670291355685377004377165534981916388864269500670194254113407889420295722693393618922326521261491502906416341 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS003G003082F01AtanValue : QI := ⟨((1666124391703 : Rat) / 1099511627776), ((1666124391705 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_23697b2cf365e6e1 : q11EdgeS003G003082F01AtanSeries.lo = N3.frac (127786102282420830541727607121325683226872856488178624730326415396480742647650267095873152778502080822990024496406075021331545700082031840008630695902343) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G003082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c26301f252461c2b : q11EdgeS003G003082F01AtanSeries.hi = N3.frac (127786102284516236251841152674853620701218025480738179411999262229800083343756494981808046369789214194687976640784053433081185240189081322833751706682233) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G003082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082F01AtanSeries_exact : atser q11EdgeS003G003082F01AtanRatio = q11EdgeS003G003082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G003082F01AtanRatio q11EdgeS003G003082F01AtanDown q11EdgeS003G003082F01AtanUp q11EdgeS003G003082F01AtanH0 q11EdgeS003G003082F01AtanP6 q11EdgeS003G003082F01AtanSeries
    q11EdgeS003G003082F01AtanDown_exact q11EdgeS003G003082F01AtanUp_exact q11EdgeS003G003082F01AtanH0_exact q11EdgeS003G003082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082F01AtanDown = N3.frac (15261762097) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G003082F01AtanUp = N3.frac (61047048389) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G003082F01AtanH0 = N3.frac (8524244957574938886532222346096645012023678452160190048308146543926165778389713363387329545874973165522032313372114213) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_22378275c4584911
  have hBridge7 : q11EdgeS003G003082F01AtanP6 = N3.frac (159682069672196156942788182461394169644114740446751183769075111822022102041800646199100973805098595017937217944506121727041) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_a98d856cfc3fc171
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (15261762097 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15261762097 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G003082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (15261762097 : Int) * (8524244957574938886532222346096645012023678452160190048308146543926165778389713363387329545874973165522032313372114213 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (130094998599060575335568854770834192743367085067694016251585869900413902443166629104039133593282888158456259978631758952718384661 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G003082F01AtanDown * q11EdgeS003G003082F01AtanH0) = N3.frac (130094998599060575335568854770834192743367085067694016251585869900413902443166629104039133593282888158456259978631758952718384661) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (15261762097 : Int) * (159682069672196156942788182461394169644114740446751183769075111822022102041800646199100973805098595017937217944506121727041 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (2437029758493636522778508080588825704051338324869220063236752142351373526837819411791546357494443602792707267951091777958222513764977 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G003082F01AtanDown * q11EdgeS003G003082F01AtanP6) = N3.frac (2437029758493636522778508080588825704051338324869220063236752142351373526837819411791546357494443602792707267951091777958222513764977) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2437029758493636522778508080588825704051338324869220063236752142351373526837819411791546357494443602792707267951091777958222513764977 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (2437029758493636522778508080588825704051338324869220063236752142351373526837819411791546357494443602792707267951091777958222513764977 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G003082F01AtanDown * q11EdgeS003G003082F01AtanP6) / (13 : Rat)) = N3.frac (2437029758493636522778508080588825704051338324869220063236752142351373526837819411791546357494443602792707267951091777958222513764977) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((130094998599060575335568854770834192743367085067694016251585869900413902443166629104039133593282888158456259978631758952718384661 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (2437029758493636522778508080588825704051338324869220063236752142351373526837819411791546357494443602792707267951091777958222513764977 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (127786102282420830541727607121325683226872856488178624730326415396480742647650267095873152778502080822990024496406075021331545700082031840008630695902343 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G003082F01AtanDown * q11EdgeS003G003082F01AtanH0) - ((q11EdgeS003G003082F01AtanDown * q11EdgeS003G003082F01AtanP6) / (13 : Rat))) = N3.frac (127786102282420830541727607121325683226872856488178624730326415396480742647650267095873152778502080822990024496406075021331545700082031840008630695902343) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((130094998599060575335568854770834192743367085067694016251585869900413902443166629104039133593282888158456259978631758952718384661 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (2437029758493636522778508080588825704051338324869220063236752142351373526837819411791546357494443602792707267951091777958222513764977 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (127786102282420847430343833482226786081933854968740753806101006740175780878342613590891693764590604538406281932900242374792912601148053090490651087192953 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G003082F01AtanDown * q11EdgeS003G003082F01AtanH0) + ((q11EdgeS003G003082F01AtanDown * q11EdgeS003G003082F01AtanP6) / (13 : Rat))) = N3.frac (127786102282420847430343833482226786081933854968740753806101006740175780878342613590891693764590604538406281932900242374792912601148053090490651087192953) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((61047048389 : Int) * 274877906944 - (15261762097 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS003G003082F01AtanUp - q11EdgeS003G003082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((127786102282420847430343833482226786081933854968740753806101006740175780878342613590891693764590604538406281932900242374792912601148053090490651087192953 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (127786102284516236251841152674853620701218025480738179411999262229800083343756494981808046369789214194687976640784053433081185240189081322833751706682233 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G003082F01AtanDown * q11EdgeS003G003082F01AtanH0) + ((q11EdgeS003G003082F01AtanDown * q11EdgeS003G003082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G003082F01AtanUp - q11EdgeS003G003082F01AtanDown)) = N3.frac (127786102284516236251841152674853620701218025480738179411999262229800083343756494981808046369789214194687976640784053433081185240189081322833751706682233) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G003082F01AtanSeries.lo = N3.frac (127786102282420830541727607121325683226872856488178624730326415396480742647650267095873152778502080822990024496406075021331545700082031840008630695902343) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_23697b2cf365e6e1
  have hBridge52 : q11EdgeS003G003082F01AtanSeries.hi = N3.frac (127786102284516236251841152674853620701218025480738179411999262229800083343756494981808046369789214194687976640784053433081185240189081322833751706682233) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c26301f252461c2b
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (127786102282420830541727607121325683226872856488178624730326415396480742647650267095873152778502080822990024496406075021331545700082031840008630695902343 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (127786102282420830541727607121325683226872856488178624730326415396480742647650267095873152778502080822990024496406075021331545700082031840008630695902343 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G003082F01AtanDown * q11EdgeS003G003082F01AtanH0) - ((q11EdgeS003G003082F01AtanDown * q11EdgeS003G003082F01AtanP6) / (13 : Rat))) = q11EdgeS003G003082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (127786102284516236251841152674853620701218025480738179411999262229800083343756494981808046369789214194687976640784053433081185240189081322833751706682233 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (127786102284516236251841152674853620701218025480738179411999262229800083343756494981808046369789214194687976640784053433081185240189081322833751706682233 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G003082F01AtanDown * q11EdgeS003G003082F01AtanH0) + ((q11EdgeS003G003082F01AtanDown * q11EdgeS003G003082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G003082F01AtanUp - q11EdgeS003G003082F01AtanDown)) = q11EdgeS003G003082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9a2842be681a33f2 : q11EdgeS003G003082F01AtanShifted.lo = N3.frac (127786102282420830541727607121325683226872856488178624730326415396480742647650267095873152778502080822990024496406075021331545700082031840008630695902343) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G003082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_424a762608df5d3a : q11EdgeS003G003082F01AtanShifted.hi = N3.frac (127786102284516236251841152674853620701218025480738179411999262229800083343756494981808046369789214194687976640784053433081185240189081322833751706682233) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G003082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082F01AtanShifted_exact : atanS q11EdgeS003G003082F01AtanReduced = q11EdgeS003G003082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G003082F01AtanReduced q11EdgeS003G003082F01AtanRatio q11EdgeS003G003082F01AtanIndex q11EdgeS003G003082F01AtanSeries q11EdgeS003G003082F01AtanShifted
    q11EdgeS003G003082F01AtanIndex_exact q11EdgeS003G003082F01AtanRatio_exact q11EdgeS003G003082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082F01AtanSeries.lo = N3.frac (127786102282420830541727607121325683226872856488178624730326415396480742647650267095873152778502080822990024496406075021331545700082031840008630695902343) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_23697b2cf365e6e1
  have hBridge5 : q11EdgeS003G003082F01AtanSeries.hi = N3.frac (127786102284516236251841152674853620701218025480738179411999262229800083343756494981808046369789214194687976640784053433081185240189081322833751706682233) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c26301f252461c2b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (127786102282420830541727607121325683226872856488178624730326415396480742647650267095873152778502080822990024496406075021331545700082031840008630695902343 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (127786102282420830541727607121325683226872856488178624730326415396480742647650267095873152778502080822990024496406075021331545700082031840008630695902343 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G003082F01AtanSeries.lo) = N3.frac (127786102282420830541727607121325683226872856488178624730326415396480742647650267095873152778502080822990024496406075021331545700082031840008630695902343) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (127786102284516236251841152674853620701218025480738179411999262229800083343756494981808046369789214194687976640784053433081185240189081322833751706682233 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (127786102284516236251841152674853620701218025480738179411999262229800083343756494981808046369789214194687976640784053433081185240189081322833751706682233 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G003082F01AtanSeries.hi) = N3.frac (127786102284516236251841152674853620701218025480738179411999262229800083343756494981808046369789214194687976640784053433081185240189081322833751706682233) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G003082F01AtanShifted.lo = N3.frac (127786102282420830541727607121325683226872856488178624730326415396480742647650267095873152778502080822990024496406075021331545700082031840008630695902343) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9a2842be681a33f2
  have hBridge17 : q11EdgeS003G003082F01AtanShifted.hi = N3.frac (127786102284516236251841152674853620701218025480738179411999262229800083343756494981808046369789214194687976640784053433081185240189081322833751706682233) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_424a762608df5d3a
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (127786102282420830541727607121325683226872856488178624730326415396480742647650267095873152778502080822990024496406075021331545700082031840008630695902343 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (127786102282420830541727607121325683226872856488178624730326415396480742647650267095873152778502080822990024496406075021331545700082031840008630695902343 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G003082F01AtanSeries.lo) = q11EdgeS003G003082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (127786102284516236251841152674853620701218025480738179411999262229800083343756494981808046369789214194687976640784053433081185240189081322833751706682233 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (127786102284516236251841152674853620701218025480738179411999262229800083343756494981808046369789214194687976640784053433081185240189081322833751706682233 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G003082F01AtanSeries.hi) = q11EdgeS003G003082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G003082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_0ed27fff18388dac : q11EdgeS003G003082F01AtanPositive.lo = N3.frac (66588943969725349599007324131567285312538258584902293114814123655563284816696226849332554492155421914579492138316736079569189637668496295633816006946112671326055883563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G003082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2006a69689111332 : q11EdgeS003G003082F01AtanPositive.hi = N3.frac (66588943969765316291390767342612907110288198582394072298763670291355685377004377165534981916388864269500670194254113407889420295722693393618922326521261491502906416341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G003082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082F01AtanPositive_exact : atanP q11EdgeS003G003082F01AtanMagnitude = q11EdgeS003G003082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G003082F01AtanMagnitude q11EdgeS003G003082F01AtanReduced q11EdgeS003G003082F01AtanShifted q11EdgeS003G003082F01AtanPositive
    q11EdgeS003G003082F01AtanReduced_exact q11EdgeS003G003082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082F01AtanMagnitude = N3.frac (1224557469819542752469) (67989839512500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (67989839512500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67989839512499999999 rfl
  have hInt7 : (1 : Int) * 67989839512500000000 < (1224557469819542752469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1156567630307042752468 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G003082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G003082F01AtanShifted.lo = N3.frac (127786102282420830541727607121325683226872856488178624730326415396480742647650267095873152778502080822990024496406075021331545700082031840008630695902343) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9a2842be681a33f2
  have hBridge24 : q11EdgeS003G003082F01AtanShifted.hi = N3.frac (127786102284516236251841152674853620701218025480738179411999262229800083343756494981808046369789214194687976640784053433081185240189081322833751706682233) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_424a762608df5d3a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (127786102284516236251841152674853620701218025480738179411999262229800083343756494981808046369789214194687976640784053433081185240189081322833751706682233 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (66588943969725349599007324131567285312538258584902293114814123655563284816696226849332554492155421914579492138316736079569189637668496295633816006946112671326055883563 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G003082F01AtanShifted.hi) = N3.frac (66588943969725349599007324131567285312538258584902293114814123655563284816696226849332554492155421914579492138316736079569189637668496295633816006946112671326055883563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (127786102282420830541727607121325683226872856488178624730326415396480742647650267095873152778502080822990024496406075021331545700082031840008630695902343 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (66588943969765316291390767342612907110288198582394072298763670291355685377004377165534981916388864269500670194254113407889420295722693393618922326521261491502906416341 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G003082F01AtanShifted.lo) = N3.frac (66588943969765316291390767342612907110288198582394072298763670291355685377004377165534981916388864269500670194254113407889420295722693393618922326521261491502906416341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G003082F01AtanPositive.lo = N3.frac (66588943969725349599007324131567285312538258584902293114814123655563284816696226849332554492155421914579492138316736079569189637668496295633816006946112671326055883563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0ed27fff18388dac
  have hBridge46 : q11EdgeS003G003082F01AtanPositive.hi = N3.frac (66588943969765316291390767342612907110288198582394072298763670291355685377004377165534981916388864269500670194254113407889420295722693393618922326521261491502906416341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2006a69689111332
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (66588943969725349599007324131567285312538258584902293114814123655563284816696226849332554492155421914579492138316736079569189637668496295633816006946112671326055883563 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (66588943969725349599007324131567285312538258584902293114814123655563284816696226849332554492155421914579492138316736079569189637668496295633816006946112671326055883563 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G003082F01AtanShifted.hi) = q11EdgeS003G003082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (66588943969765316291390767342612907110288198582394072298763670291355685377004377165534981916388864269500670194254113407889420295722693393618922326521261491502906416341 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (66588943969765316291390767342612907110288198582394072298763670291355685377004377165534981916388864269500670194254113407889420295722693393618922326521261491502906416341 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G003082F01AtanShifted.lo) = q11EdgeS003G003082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G003082F01AtanValue_exact : atanI q11EdgeS003G003082F01AtanArgument = q11EdgeS003G003082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G003082F01AtanArgument q11EdgeS003G003082F01AtanMagnitude q11EdgeS003G003082F01AtanPositive q11EdgeS003G003082F01AtanValue
    q11EdgeS003G003082F01AtanMagnitude_exact q11EdgeS003G003082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082F01AtanArgument = N3.frac (1224557469819542752469) (67989839512500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (67989839512500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67989839512499999999 rfl
  have hInt7 : (0 : Int) * 67989839512500000000 ≤ (1224557469819542752469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1224557469819542752469 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G003082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G003082F01AtanPositive.lo = N3.frac (66588943969725349599007324131567285312538258584902293114814123655563284816696226849332554492155421914579492138316736079569189637668496295633816006946112671326055883563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0ed27fff18388dac
  have hBridge10 : q11EdgeS003G003082F01AtanPositive.hi = N3.frac (66588943969765316291390767342612907110288198582394072298763670291355685377004377165534981916388864269500670194254113407889420295722693393618922326521261491502906416341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2006a69689111332
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1666124391703 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (66588943969725349599007324131567285312538258584902293114814123655563284816696226849332554492155421914579492138316736079569189637668496295633816006946112671326055883563 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 30396532042199889606495711429710065264717121690960723850769589598234432426083434042756725226577320307800207317595100085667780079692936863442786528411384978296052645888 rfl
  have hInt13 : (66588943969725349599007324131567285312538258584902293114814123655563284816696226849332554492155421914579492138316736079569189637668496295633816006946112671326055883563 : Int) * 1099511627776 < ((1666124391703 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13546956535607569788061803325300302311047129351646659114996262041242089441146672944218021152327365892479293967518575329433924315455044640189038777188615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS003G003082F01AtanPositive.lo) = N3.frac (1666124391703) 1099511627776 := root129_rdn_cert (1666124391703 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1666124391705 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (66588943969765316291390767342612907110288198582394072298763670291355685377004377165534981916388864269500670194254113407889420295722693393618922326521261491502906416341 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 30396886463734736340366122516803678537468358371072295062330701633786720886273410997197091522919842566757633814176219299515971718884574600307293252906226466087675887615 rfl
  have hInt17 : (66588943969765316291390767342612907110288198582394072298763670291355685377004377165534981916388864269500670194254113407889420295722693393618922326521261491502906416341 : Int) * 1099511627776 ≤ (1666124391705 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13546602114072723054191392238206689038295892671535087903435150005689800980956695989777654855984843633521867470937456115585732676263406903324532052693773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS003G003082F01AtanPositive.hi) = N3.frac (1666124391705) 1099511627776 := root129_rup_cert (1666124391705 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G003082F01AtanValue.lo = N3.frac (1666124391703) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G003082F01AtanValue.hi = N3.frac (1666124391705) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1666124391703 : Int) * 1099511627776 = (1666124391703 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G003082F01AtanPositive.lo) = q11EdgeS003G003082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1666124391705 : Int) * 1099511627776 = (1666124391705 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G003082F01AtanPositive.hi) = q11EdgeS003G003082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G003082F01 : EV := ⟨⟨((1889116556425 : Rat) / 1099511627776), ((944558278215 : Rat) / 549755813888)⟩, ⟨((2986896689583 : Rat) / 2199023255552), ((2986896689585 : Rat) / 2199023255552)⟩, ⟨((1666124391703 : Rat) / 1099511627776), ((1666124391705 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G003082F01AtU_exact : edge q11EdgeS003G003082F01U q11EdgeS003G003082Y = q11EdgeS003G003082F01 := by
  refine q11Edge082_exact q11EdgeS003G003082F01U q11EdgeS003G003082Y q11EdgeS003G003082F01LogArgument q11EdgeS003G003082F01AtanArgument q11EdgeS003G003082F01LogValue q11EdgeS003G003082F01AtanValue q11EdgeS003G003082F01
    q11EdgeS003G003082F01LogArgument_exact q11EdgeS003G003082F01AtanArgument_exact q11EdgeS003G003082F01LogValue_exact q11EdgeS003G003082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082F01U = N3.frac (1224557469819542752469) (315320765905721405000) := rfl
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
  have hInt18 : (0 : Int) * 315320765905721405000 ≤ (1224557469819542752469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1224557469819542752469 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G003082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (63064153181144281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63064153181144280 rfl
  have hInt22 : (0 : Int) * 63064153181144281 ≤ (13597967902500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13597967902500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G003082F01LogValue.lo = N3.frac (2986896689583) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G003082F01LogValue.hi = N3.frac (2986896689585) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2986896689583 : Int) * (2199023255552 : Int) = (2986896689583 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082F01LogValue.lo) = N3.frac (2986896689583) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2986896689585 : Int) * (2199023255552 : Int) = (2986896689585 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082F01LogValue.hi) = N3.frac (2986896689585) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G003082F01AtanValue.lo = N3.frac (1666124391703) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G003082F01AtanValue.hi = N3.frac (1666124391705) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2986896689583 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (787873434031 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082F01LogValue.lo) - (1 : Rat)) = N3.frac (787873434031) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (693397697185149569926231490560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1224557469819542752469 : Int) * (787873434031 : Int) * (693397697185149569926231490560000 : Int) = (964796298915035790261968833872539 : Int) * 315320765905721405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G003082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082F01LogValue.lo) - (1 : Rat))) = N3.frac (964796298915035790261968833872539) (693397697185149569926231490560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (63064153181144281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2166867803703592406019473408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (13597967902500000 : Int) * (1666124391703 : Int) * (2166867803703592406019473408 : Int) = (707997062498429103529921875 : Int) * 63064153181144281 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G003082Y * q11EdgeS003G003082F01AtanValue.lo) = N3.frac (707997062498429103529921875) (2166867803703592406019473408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (693397697185149569926231490560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2166867803703592406019473408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (693397697185149569926231490560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((964796298915035790261968833872539 : Int) * 2166867803703592406019473408 + (707997062498429103529921875 : Int) * 693397697185149569926231490560000) * (693397697185149569926231490560000 : Int) = (1191355358914533103391543833872539 : Int) * 693397697185149569926231490560000 * 2166867803703592406019473408 := rfl
  have hBridge57 : ((q11EdgeS003G003082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082F01AtanValue.lo)) = N3.frac (1191355358914533103391543833872539) (693397697185149569926231490560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2986896689585 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (787873434033 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082F01LogValue.hi) - (1 : Rat)) = N3.frac (787873434033) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (693397697185149569926231490560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1224557469819542752469 : Int) * (787873434033 : Int) * (693397697185149569926231490560000 : Int) = (964796298917484905201607919377477 : Int) * 315320765905721405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G003082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082F01LogValue.hi) - (1 : Rat))) = N3.frac (964796298917484905201607919377477) (693397697185149569926231490560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (63064153181144281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2166867803703592406019473408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (13597967902500000 : Int) * (1666124391705 : Int) * (2166867803703592406019473408 : Int) = (707997062499278976523828125 : Int) * 63064153181144281 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G003082Y * q11EdgeS003G003082F01AtanValue.hi) = N3.frac (707997062499278976523828125) (2166867803703592406019473408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (693397697185149569926231490560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2166867803703592406019473408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (693397697185149569926231490560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((964796298917484905201607919377477 : Int) * 2166867803703592406019473408 + (707997062499278976523828125 : Int) * 693397697185149569926231490560000) * (693397697185149569926231490560000 : Int) = (1191355358917254177689232919377477 : Int) * 693397697185149569926231490560000 * 2166867803703592406019473408 := rfl
  have hBridge77 : ((q11EdgeS003G003082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082F01AtanValue.hi)) = N3.frac (1191355358917254177689232919377477) (693397697185149569926231490560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (693397697185149569926231490560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1889116556425 : Int) * 693397697185149569926231490560000 ≤ (1191355358914533103391543833872539 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 344333785461092330748986748043264 rfl
  have hInt80 : (1191355358914533103391543833872539 : Int) * 1099511627776 < ((1889116556425 : Int)+1) * 693397697185149569926231490560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 349063911724057239177244742516735 rfl
  have hBridge81 : (rdn ((q11EdgeS003G003082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082F01AtanValue.lo))) = N3.frac (1889116556425) 1099511627776 := root129_rdn_cert (1889116556425 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (693397697185149569926231490560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1889116556430 : Int)-1) * 693397697185149569926231490560000 < (1191355358917254177689232919377477 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 562595827072056449727288051761151 rfl
  have hInt84 : (1191355358917254177689232919377477 : Int) * 1099511627776 ≤ (1889116556430 : Int) * 693397697185149569926231490560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 130801870113093120198943438798848 rfl
  have hBridge85 : (rup ((q11EdgeS003G003082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082F01AtanValue.hi))) = N3.frac (1889116556430) 1099511627776 := root129_rup_cert (1889116556430 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G003082F01.g.lo = N3.frac (1889116556425) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1889116556425 : Int) * 1099511627776 = (1889116556425 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G003082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082F01AtanValue.lo))) = q11EdgeS003G003082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G003082F01.g.hi = N3.frac (944558278215) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1889116556430 : Int) * 549755813888 = (944558278215 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G003082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082F01AtanValue.hi))) = q11EdgeS003G003082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G003082F01.l.lo = N3.frac (2986896689583) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2986896689583 : Int) * 2199023255552 = (2986896689583 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082F01LogValue.lo) = q11EdgeS003G003082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G003082F01.l.hi = N3.frac (2986896689585) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2986896689585 : Int) * 2199023255552 = (2986896689585 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082F01LogValue.hi) = q11EdgeS003G003082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G003082F01.a.lo = N3.frac (1666124391703) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1666124391703 : Int) * 1099511627776 = (1666124391703 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G003082F01AtanValue.lo = q11EdgeS003G003082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G003082F01.a.hi = N3.frac (1666124391705) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1666124391705 : Int) * 1099511627776 = (1666124391705 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G003082F01AtanValue.hi = q11EdgeS003G003082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G003082F01_exact : edge (q11EdgeS003G003082X + frequencyEdge 1) q11EdgeS003G003082Y = q11EdgeS003G003082F01 := by
  rw [q11EdgeS003G003082F01U_exact]
  exact q11EdgeS003G003082F01AtU_exact

end Li2Lean.P0.Q11Data
end
