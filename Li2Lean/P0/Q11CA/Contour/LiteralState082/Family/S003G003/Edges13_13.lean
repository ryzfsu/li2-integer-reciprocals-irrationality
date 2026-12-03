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
def q11EdgeS003G003082F04U : Rat := ((2170519767536706967469 : Rat) / 315320765905721405000)
def q11EdgeS003G003082F04LogArgument : Rat := ((4715778679544535959481891538375770224265961 : Rat) / 99427185411370758423280913475174025000000)
def q11EdgeS003G003082F04AtanArgument : Rat := ((2170519767536706967469 : Rat) / 67989839512500000000)
theorem q11EdgeS003G003082F04U_exact : q11EdgeS003G003082X + frequencyEdge 4 = q11EdgeS003G003082F04U := by
  have hBridge1 : q11EdgeS003G003082X = N3.frac (751576320960960644969) (315320765905721405000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751576320960960644969 : Int) * 2 + (9 : Int) * 315320765905721405000) * (315320765905721405000 : Int) = (2170519767536706967469 : Int) * 315320765905721405000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G003082X + frequencyEdge 4) = N3.frac (2170519767536706967469) (315320765905721405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G003082F04U = N3.frac (2170519767536706967469) (315320765905721405000) := rfl
  have hInt9 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2170519767536706967469 : Int) * 315320765905721405000 = (2170519767536706967469 : Int) * 315320765905721405000 := rfl
  have hBridge12 : (q11EdgeS003G003082X + frequencyEdge 4) = q11EdgeS003G003082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G003082F04LogArgument_exact : q11EdgeS003G003082F04U ^ 2 + q11EdgeS003G003082Y ^ 2 = q11EdgeS003G003082F04LogArgument := by
  have hBridge1 : q11EdgeS003G003082F04U = N3.frac (2170519767536706967469) (315320765905721405000) := rfl
  have hInt2 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2170519767536706967469 : Int) * (2170519767536706967469 : Int) * (99427185411370758423280913475174025000000 : Int) = (4711156061267600453244235288375770224265961 : Int) * 315320765905721405000 * 315320765905721405000 := rfl
  have hBridge6 : (q11EdgeS003G003082F04U * q11EdgeS003G003082F04U) = N3.frac (4711156061267600453244235288375770224265961) (99427185411370758423280913475174025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F04U ^ 2) = (q11EdgeS003G003082F04U * q11EdgeS003G003082F04U) := pow_two q11EdgeS003G003082F04U
  have hBridge8 : (q11EdgeS003G003082F04U ^ 2) = N3.frac (4711156061267600453244235288375770224265961) (99427185411370758423280913475174025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((4711156061267600453244235288375770224265961 : Int) * 3977087416454830336931236539006961 + (184904731077420249506250000000000 : Int) * 99427185411370758423280913475174025000000) * (99427185411370758423280913475174025000000 : Int) = (4715778679544535959481891538375770224265961 : Int) * 99427185411370758423280913475174025000000 * 3977087416454830336931236539006961 := rfl
  have hBridge21 : ((q11EdgeS003G003082F04U ^ 2) + (q11EdgeS003G003082Y ^ 2)) = N3.frac (4715778679544535959481891538375770224265961) (99427185411370758423280913475174025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G003082F04LogArgument = N3.frac (4715778679544535959481891538375770224265961) (99427185411370758423280913475174025000000) := rfl
  have hInt23 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4715778679544535959481891538375770224265961 : Int) * 99427185411370758423280913475174025000000 = (4715778679544535959481891538375770224265961 : Int) * 99427185411370758423280913475174025000000 := rfl
  have hBridge26 : ((q11EdgeS003G003082F04U ^ 2) + (q11EdgeS003G003082Y ^ 2)) = q11EdgeS003G003082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G003082F04AtanArgument_exact : q11EdgeS003G003082F04U / q11EdgeS003G003082Y = q11EdgeS003G003082F04AtanArgument := by
  have hBridge1 : q11EdgeS003G003082F04U = N3.frac (2170519767536706967469) (315320765905721405000) := rfl
  have hBridge2 : q11EdgeS003G003082Y = N3.frac (13597967902500000) (63064153181144281) := rfl
  have hInt3 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (63064153181144281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (67989839512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13597967902500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2170519767536706967469 : Int) * 63064153181144281 * (67989839512500000000 : Int) = (2170519767536706967469 : Int) * 315320765905721405000 * (13597967902500000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G003082F04U / q11EdgeS003G003082Y) = N3.frac (2170519767536706967469) (67989839512500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G003082F04AtanArgument = N3.frac (2170519767536706967469) (67989839512500000000) := rfl
  have hInt10 : (67989839512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (67989839512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2170519767536706967469 : Int) * 67989839512500000000 = (2170519767536706967469 : Int) * 67989839512500000000 := rfl
  have hBridge13 : (q11EdgeS003G003082F04U / q11EdgeS003G003082Y) = q11EdgeS003G003082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G003082F04LogK : Int := 6
def q11EdgeS003G003082F04LogDown : Rat := ((814832085209 : Rat) / 1099511627776)
def q11EdgeS003G003082F04LogUp : Rat := ((407416042605 : Rat) / 549755813888)
def q11EdgeS003G003082F04LogY : Rat := ((-284679542567 : Rat) / 1914343712985)
theorem q11EdgeS003G003082F04LogK_exact : logRed q11EdgeS003G003082F04LogArgument = q11EdgeS003G003082F04LogK := by
  have hBridge1 : q11EdgeS003G003082F04LogArgument = N3.frac (4715778679544535959481891538375770224265961) (99427185411370758423280913475174025000000) := rfl
  have hInt2 : (99427185411370758423280913475174025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (21334960924106580842223280362745503679641 : Int) * 4715778679544535959481891538375770224265961 + (-1011905883069596246794514272084587718901909 : Int) * 99427185411370758423280913475174025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G003082F04LogArgument.num = (4715778679544535959481891538375770224265961 : Int) ∧ q11EdgeS003G003082F04LogArgument.den = (99427185411370758423280913475174025000000 : Nat) := N3.canonical hInt2 (21334960924106580842223280362745503679641) (-1011905883069596246794514272084587718901909) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4715778679544535959481891538375770224265961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4715778679544535959481891538375770224265961 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4715778679544535959481891538375770224265961 = 141 := N3.log2 hInt5 hInt6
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
  have hInt21 : (4715778679544535959481891538375770224265961 : Int) * 1 * (3181669933163864269544989231205568800000000 : Int) = (4715778679544535959481891538375770224265961 : Int) * 99427185411370758423280913475174025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G003082F04LogArgument / pow2z (5 : Int)) = N3.frac (4715778679544535959481891538375770224265961) (3181669933163864269544989231205568800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3181669933163864269544989231205568800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3181669933163864269544989231205568799999999 rfl
  have hInt41 : (4 : Int) * 3181669933163864269544989231205568800000000 < (4715778679544535959481891538375770224265961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1420656305978150800265717690305035472797882 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G003082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 136 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G003082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G003082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4715778679544535959481891538375770224265961 : Int) - (Nat.log2 99427185411370758423280913475174025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G003082F04LogArgument (5) he hBridge42
theorem q11EdgeS003G003082F04LogDown_exact : rdn (q11EdgeS003G003082F04LogArgument / pow2z q11EdgeS003G003082F04LogK) = q11EdgeS003G003082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G003082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G003082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G003082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082F04LogArgument = N3.frac (4715778679544535959481891538375770224265961) (99427185411370758423280913475174025000000) := rfl
  have hInt10 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6363339866327728539089978462411137600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4715778679544535959481891538375770224265961 : Int) * 1 * (6363339866327728539089978462411137600000000 : Int) = (4715778679544535959481891538375770224265961 : Int) * 99427185411370758423280913475174025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082F04LogArgument / pow2z q11EdgeS003G003082F04LogK) = N3.frac (4715778679544535959481891538375770224265961) (6363339866327728539089978462411137600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6363339866327728539089978462411137600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (814832085209 : Int) * 6363339866327728539089978462411137600000000 ≤ (4715778679544535959481891538375770224265961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3986236213314129153657013966595595458932736 rfl
  have hInt18 : (4715778679544535959481891538375770224265961 : Int) * 1099511627776 < ((814832085209 : Int)+1) * 6363339866327728539089978462411137600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2377103653013599385432964495815542141067263 rfl
  have hBridge19 : (rdn (q11EdgeS003G003082F04LogArgument / pow2z q11EdgeS003G003082F04LogK)) = N3.frac (814832085209) 1099511627776 := root129_rdn_cert (814832085209 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G003082F04LogDown = N3.frac (814832085209) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (814832085209 : Int) * 1099511627776 = (814832085209 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G003082F04LogArgument / pow2z q11EdgeS003G003082F04LogK)) = q11EdgeS003G003082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G003082F04LogUp_exact : rup (q11EdgeS003G003082F04LogArgument / pow2z q11EdgeS003G003082F04LogK) = q11EdgeS003G003082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G003082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G003082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G003082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082F04LogArgument = N3.frac (4715778679544535959481891538375770224265961) (99427185411370758423280913475174025000000) := rfl
  have hInt10 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6363339866327728539089978462411137600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4715778679544535959481891538375770224265961 : Int) * 1 * (6363339866327728539089978462411137600000000 : Int) = (4715778679544535959481891538375770224265961 : Int) * 99427185411370758423280913475174025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082F04LogArgument / pow2z q11EdgeS003G003082F04LogK) = N3.frac (4715778679544535959481891538375770224265961) (6363339866327728539089978462411137600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6363339866327728539089978462411137600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((814832085210 : Int)-1) * 6363339866327728539089978462411137600000000 < (4715778679544535959481891538375770224265961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3986236213314129153657013966595595458932735 rfl
  have hInt18 : (4715778679544535959481891538375770224265961 : Int) * 1099511627776 ≤ (814832085210 : Int) * 6363339866327728539089978462411137600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2377103653013599385432964495815542141067264 rfl
  have hBridge19 : (rup (q11EdgeS003G003082F04LogArgument / pow2z q11EdgeS003G003082F04LogK)) = N3.frac (814832085210) 1099511627776 := root129_rup_cert (814832085210 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G003082F04LogUp = N3.frac (407416042605) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (814832085210 : Int) * 549755813888 = (407416042605 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G003082F04LogArgument / pow2z q11EdgeS003G003082F04LogK)) = q11EdgeS003G003082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G003082F04LogY_exact : logCoordinate q11EdgeS003G003082F04LogDown = q11EdgeS003G003082F04LogY := by
  have hBridge1 : q11EdgeS003G003082F04LogDown = N3.frac (814832085209) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((814832085209 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-284679542567 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G003082F04LogDown - (1 : Rat)) = N3.frac (-284679542567) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((814832085209 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1914343712985 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G003082F04LogDown + (1 : Rat)) = N3.frac (1914343712985) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1914343712985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1914343712985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-284679542567 : Int) * 1099511627776 * (1914343712985 : Int) = (-284679542567 : Int) * 1099511627776 * (1914343712985 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G003082F04LogDown - (1 : Rat)) / (q11EdgeS003G003082F04LogDown + (1 : Rat))) = N3.frac (-284679542567) (1914343712985) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G003082F04LogDown = ((q11EdgeS003G003082F04LogDown - (1 : Rat)) / (q11EdgeS003G003082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G003082F04LogDown = N3.frac (-284679542567) (1914343712985) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G003082F04LogY = N3.frac (-284679542567) (1914343712985) := rfl
  have hInt23 : (1914343712985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1914343712985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-284679542567 : Int) * 1914343712985 = (-284679542567 : Int) * 1914343712985 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G003082F04LogDown = q11EdgeS003G003082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G003082F04LogH0 : Rat := ((271306721946420198626813162135948531834170241212103873755371060746599498416971065366087453703366849146768704361283317971212 : Rat) / 269294872491221508945389135348430343065906504586485932959287158429683328151330639659325686922067095946102045093066962890625)
def q11EdgeS003G003082F04LogH1 : Rat := ((24824640110019045855848952252295962048757305769157716802944163276370010162619596143594446250657083 : Rat) / 73483232354277412355498369255064919659078424689104006566262901562454243484653465626891761669140625)
def q11EdgeS003G003082F04LogH2 : Rat := ((4074770173368679344732064150499717808651671597389216447991540430417023072 : Rat) / 20051571674127383309320926734215767200161602999650221233260239892123390625)
def q11EdgeS003G003082F04LogH3 : Rat := ((5567340505935287900373308817806003711257628582261 : Rat) / 38300692498794870696927132941273223401467699644375)
def q11EdgeS003G003082F04LogH4 : Rat := ((506681633870402023682196 : Rat) / 4479092262877461848190275)
def q11EdgeS003G003082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G003082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G003082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G003082F04LogP1 : Rat := ((81042441956156364949489 : Rat) / 3664711851445196057610225)
def q11EdgeS003G003082F04LogP2 : Rat := ((6567877398216973500621854758718396697521361121 : Rat) / 13430112954122876737883540122264636777138024550625)
def q11EdgeS003G003082F04LogP3 : Rat := ((532276822820150358635758935988585237137693494100740584719183693417169 : Rat) / 49217494109221759031969547438529610400396661908232361208911497917030140625)
def q11EdgeS003G003082F04LogP4 : Rat := ((43137013518009361105445515129222704240265056090263703783860971254469725459813052092490376641 : Rat) / 180367933960499103054405088171522984617737951509618925208099849289660415825967597447825233187890625)
def q11EdgeS003G003082F04LogP5 : Rat := ((3495928914195206124992561999321632996965058379706641542252656168331000710079758324403859057606645933295688550486449 : Rat) / 660996505205725521956864241309783569343588693075920017263704843418313623644175206436526686081437417322250474319346181640625)
def q11EdgeS003G003082F04LogP6 : Rat := ((283318616111513737586250654782575158909199695893362342539549974196182656083070759343472010522048200026538625470442306250552533224263974561 : Rat) / 2422361726391278551580206664514714349770069416633340172984297935406619905039942601059020029671369971142146215326653667948820035122810064707275390625)
theorem q11EdgeS003G003082F04LogH6_exact : hsum (q11EdgeS003G003082F04LogY ^ 2) 6 0 = q11EdgeS003G003082F04LogH6 := by
  have hBridge1 : q11EdgeS003G003082F04LogY = N3.frac (-284679542567) (1914343712985) := rfl
  have hInt2 : (1914343712985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1914343712985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3664711851445196057610225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-284679542567 : Int) * (-284679542567 : Int) * (3664711851445196057610225 : Int) = (81042441956156364949489 : Int) * 1914343712985 * 1914343712985 := rfl
  have hBridge6 : (q11EdgeS003G003082F04LogY * q11EdgeS003G003082F04LogY) = N3.frac (81042441956156364949489) (3664711851445196057610225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F04LogY ^ 2) = (q11EdgeS003G003082F04LogY * q11EdgeS003G003082F04LogY) := pow_two q11EdgeS003G003082F04LogY
  have hBridge8 : (q11EdgeS003G003082F04LogY ^ 2) = N3.frac (81042441956156364949489) (3664711851445196057610225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G003082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G003082F04LogH5_exact : hsum (q11EdgeS003G003082F04LogY ^ 2) 5 1 = q11EdgeS003G003082F04LogH5 := by
  have hBridge1 : q11EdgeS003G003082F04LogY = N3.frac (-284679542567) (1914343712985) := rfl
  have hInt2 : (1914343712985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1914343712985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3664711851445196057610225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-284679542567 : Int) * (-284679542567 : Int) * (3664711851445196057610225 : Int) = (81042441956156364949489 : Int) * 1914343712985 * 1914343712985 := rfl
  have hBridge6 : (q11EdgeS003G003082F04LogY * q11EdgeS003G003082F04LogY) = N3.frac (81042441956156364949489) (3664711851445196057610225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F04LogY ^ 2) = (q11EdgeS003G003082F04LogY * q11EdgeS003G003082F04LogY) := pow_two q11EdgeS003G003082F04LogY
  have hBridge8 : (q11EdgeS003G003082F04LogY ^ 2) = N3.frac (81042441956156364949489) (3664711851445196057610225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3664711851445196057610225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (81042441956156364949489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3664711851445196057610225 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G003082F04LogY ^ 2) * q11EdgeS003G003082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G003082F04LogY ^ 2) * q11EdgeS003G003082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G003082F04LogY ^ 2) * q11EdgeS003G003082F04LogH6)) = q11EdgeS003G003082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082F04LogY ^ 2) 5 0 q11EdgeS003G003082F04LogH6 q11EdgeS003G003082F04LogH5 q11EdgeS003G003082F04LogH6_exact hBridge32
theorem q11EdgeS003G003082F04LogH4_exact : hsum (q11EdgeS003G003082F04LogY ^ 2) 4 2 = q11EdgeS003G003082F04LogH4 := by
  have hBridge1 : q11EdgeS003G003082F04LogY = N3.frac (-284679542567) (1914343712985) := rfl
  have hInt2 : (1914343712985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1914343712985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3664711851445196057610225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-284679542567 : Int) * (-284679542567 : Int) * (3664711851445196057610225 : Int) = (81042441956156364949489 : Int) * 1914343712985 * 1914343712985 := rfl
  have hBridge6 : (q11EdgeS003G003082F04LogY * q11EdgeS003G003082F04LogY) = N3.frac (81042441956156364949489) (3664711851445196057610225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F04LogY ^ 2) = (q11EdgeS003G003082F04LogY * q11EdgeS003G003082F04LogY) := pow_two q11EdgeS003G003082F04LogY
  have hBridge8 : (q11EdgeS003G003082F04LogY ^ 2) = N3.frac (81042441956156364949489) (3664711851445196057610225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082F04LogH4 = N3.frac (506681633870402023682196) (4479092262877461848190275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3664711851445196057610225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40311830365897156633712475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (81042441956156364949489 : Int) * (1 : Int) * (40311830365897156633712475 : Int) = (81042441956156364949489 : Int) * 3664711851445196057610225 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G003082F04LogY ^ 2) * q11EdgeS003G003082F04LogH5) = N3.frac (81042441956156364949489) (40311830365897156633712475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40311830365897156633712475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4479092262877461848190275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40311830365897156633712475 + (81042441956156364949489 : Int) * 9) * (4479092262877461848190275 : Int) = (506681633870402023682196 : Int) * 9 * 40311830365897156633712475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G003082F04LogY ^ 2) * q11EdgeS003G003082F04LogH5)) = N3.frac (506681633870402023682196) (4479092262877461848190275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4479092262877461848190275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4479092262877461848190275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (506681633870402023682196 : Int) * 4479092262877461848190275 = (506681633870402023682196 : Int) * 4479092262877461848190275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G003082F04LogY ^ 2) * q11EdgeS003G003082F04LogH5)) = q11EdgeS003G003082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082F04LogY ^ 2) 4 1 q11EdgeS003G003082F04LogH5 q11EdgeS003G003082F04LogH4 q11EdgeS003G003082F04LogH5_exact hBridge32
theorem q11EdgeS003G003082F04LogH3_exact : hsum (q11EdgeS003G003082F04LogY ^ 2) 3 3 = q11EdgeS003G003082F04LogH3 := by
  have hBridge1 : q11EdgeS003G003082F04LogY = N3.frac (-284679542567) (1914343712985) := rfl
  have hInt2 : (1914343712985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1914343712985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3664711851445196057610225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-284679542567 : Int) * (-284679542567 : Int) * (3664711851445196057610225 : Int) = (81042441956156364949489 : Int) * 1914343712985 * 1914343712985 := rfl
  have hBridge6 : (q11EdgeS003G003082F04LogY * q11EdgeS003G003082F04LogY) = N3.frac (81042441956156364949489) (3664711851445196057610225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F04LogY ^ 2) = (q11EdgeS003G003082F04LogY * q11EdgeS003G003082F04LogY) := pow_two q11EdgeS003G003082F04LogY
  have hBridge8 : (q11EdgeS003G003082F04LogY ^ 2) = N3.frac (81042441956156364949489) (3664711851445196057610225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082F04LogH3 = N3.frac (5567340505935287900373308817806003711257628582261) (38300692498794870696927132941273223401467699644375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082F04LogH4 = N3.frac (506681633870402023682196) (4479092262877461848190275) := rfl
  have hInt19 : (3664711851445196057610225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4479092262877461848190275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5471527499827838670989590420181889057352528520625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (81042441956156364949489 : Int) * (506681633870402023682196 : Int) * (5471527499827838670989590420181889057352528520625 : Int) = (13687572301064175626245485374873521986442865948 : Int) * 3664711851445196057610225 * 4479092262877461848190275 := rfl
  have hBridge23 : ((q11EdgeS003G003082F04LogY ^ 2) * q11EdgeS003G003082F04LogH4) = N3.frac (13687572301064175626245485374873521986442865948) (5471527499827838670989590420181889057352528520625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5471527499827838670989590420181889057352528520625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (38300692498794870696927132941273223401467699644375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5471527499827838670989590420181889057352528520625 + (13687572301064175626245485374873521986442865948 : Int) * 7) * (38300692498794870696927132941273223401467699644375 : Int) = (5567340505935287900373308817806003711257628582261 : Int) * 7 * 5471527499827838670989590420181889057352528520625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G003082F04LogY ^ 2) * q11EdgeS003G003082F04LogH4)) = N3.frac (5567340505935287900373308817806003711257628582261) (38300692498794870696927132941273223401467699644375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (38300692498794870696927132941273223401467699644375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (38300692498794870696927132941273223401467699644375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5567340505935287900373308817806003711257628582261 : Int) * 38300692498794870696927132941273223401467699644375 = (5567340505935287900373308817806003711257628582261 : Int) * 38300692498794870696927132941273223401467699644375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G003082F04LogY ^ 2) * q11EdgeS003G003082F04LogH4)) = q11EdgeS003G003082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082F04LogY ^ 2) 3 2 q11EdgeS003G003082F04LogH4 q11EdgeS003G003082F04LogH3 q11EdgeS003G003082F04LogH4_exact hBridge32
theorem q11EdgeS003G003082F04LogH2_exact : hsum (q11EdgeS003G003082F04LogY ^ 2) 2 4 = q11EdgeS003G003082F04LogH2 := by
  have hBridge1 : q11EdgeS003G003082F04LogY = N3.frac (-284679542567) (1914343712985) := rfl
  have hInt2 : (1914343712985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1914343712985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3664711851445196057610225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-284679542567 : Int) * (-284679542567 : Int) * (3664711851445196057610225 : Int) = (81042441956156364949489 : Int) * 1914343712985 * 1914343712985 := rfl
  have hBridge6 : (q11EdgeS003G003082F04LogY * q11EdgeS003G003082F04LogY) = N3.frac (81042441956156364949489) (3664711851445196057610225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F04LogY ^ 2) = (q11EdgeS003G003082F04LogY * q11EdgeS003G003082F04LogY) := pow_two q11EdgeS003G003082F04LogY
  have hBridge8 : (q11EdgeS003G003082F04LogY ^ 2) = N3.frac (81042441956156364949489) (3664711851445196057610225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082F04LogH2 = N3.frac (4074770173368679344732064150499717808651671597389216447991540430417023072) (20051571674127383309320926734215767200161602999650221233260239892123390625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082F04LogH3 = N3.frac (5567340505935287900373308817806003711257628582261) (38300692498794870696927132941273223401467699644375) := rfl
  have hInt19 : (3664711851445196057610225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (38300692498794870696927132941273223401467699644375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20051571674127383309320926734215767200161602999650221233260239892123390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (81042441956156364949489 : Int) * (5567340505935287900373308817806003711257628582261 : Int) * (20051571674127383309320926734215767200161602999650221233260239892123390625 : Int) = (64455838543202682867878803656564368619350997459172201339492451992344947 : Int) * 3664711851445196057610225 * 38300692498794870696927132941273223401467699644375 := rfl
  have hBridge23 : ((q11EdgeS003G003082F04LogY ^ 2) * q11EdgeS003G003082F04LogH3) = N3.frac (64455838543202682867878803656564368619350997459172201339492451992344947) (20051571674127383309320926734215767200161602999650221233260239892123390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20051571674127383309320926734215767200161602999650221233260239892123390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20051571674127383309320926734215767200161602999650221233260239892123390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 20051571674127383309320926734215767200161602999650221233260239892123390625 + (64455838543202682867878803656564368619350997459172201339492451992344947 : Int) * 5) * (20051571674127383309320926734215767200161602999650221233260239892123390625 : Int) = (4074770173368679344732064150499717808651671597389216447991540430417023072 : Int) * 5 * 20051571674127383309320926734215767200161602999650221233260239892123390625 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G003082F04LogY ^ 2) * q11EdgeS003G003082F04LogH3)) = N3.frac (4074770173368679344732064150499717808651671597389216447991540430417023072) (20051571674127383309320926734215767200161602999650221233260239892123390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20051571674127383309320926734215767200161602999650221233260239892123390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20051571674127383309320926734215767200161602999650221233260239892123390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4074770173368679344732064150499717808651671597389216447991540430417023072 : Int) * 20051571674127383309320926734215767200161602999650221233260239892123390625 = (4074770173368679344732064150499717808651671597389216447991540430417023072 : Int) * 20051571674127383309320926734215767200161602999650221233260239892123390625 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G003082F04LogY ^ 2) * q11EdgeS003G003082F04LogH3)) = q11EdgeS003G003082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082F04LogY ^ 2) 2 3 q11EdgeS003G003082F04LogH3 q11EdgeS003G003082F04LogH2 q11EdgeS003G003082F04LogH3_exact hBridge32
theorem q11EdgeS003G003082F04LogH1_exact : hsum (q11EdgeS003G003082F04LogY ^ 2) 1 5 = q11EdgeS003G003082F04LogH1 := by
  have hBridge1 : q11EdgeS003G003082F04LogY = N3.frac (-284679542567) (1914343712985) := rfl
  have hInt2 : (1914343712985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1914343712985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3664711851445196057610225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-284679542567 : Int) * (-284679542567 : Int) * (3664711851445196057610225 : Int) = (81042441956156364949489 : Int) * 1914343712985 * 1914343712985 := rfl
  have hBridge6 : (q11EdgeS003G003082F04LogY * q11EdgeS003G003082F04LogY) = N3.frac (81042441956156364949489) (3664711851445196057610225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F04LogY ^ 2) = (q11EdgeS003G003082F04LogY * q11EdgeS003G003082F04LogY) := pow_two q11EdgeS003G003082F04LogY
  have hBridge8 : (q11EdgeS003G003082F04LogY ^ 2) = N3.frac (81042441956156364949489) (3664711851445196057610225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082F04LogH1 = N3.frac (24824640110019045855848952252295962048757305769157716802944163276370010162619596143594446250657083) (73483232354277412355498369255064919659078424689104006566262901562454243484653465626891761669140625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082F04LogH2 = N3.frac (4074770173368679344732064150499717808651671597389216447991540430417023072) (20051571674127383309320926734215767200161602999650221233260239892123390625) := rfl
  have hInt19 : (3664711851445196057610225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20051571674127383309320926734215767200161602999650221233260239892123390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (73483232354277412355498369255064919659078424689104006566262901562454243484653465626891761669140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (81042441956156364949489 : Int) * (4074770173368679344732064150499717808651671597389216447991540430417023072 : Int) * (73483232354277412355498369255064919659078424689104006566262901562454243484653465626891761669140625 : Int) = (330229325259908404016162500607655495731164206123047947523196088885262334401774267963859027610208 : Int) * 3664711851445196057610225 * 20051571674127383309320926734215767200161602999650221233260239892123390625 := rfl
  have hBridge23 : ((q11EdgeS003G003082F04LogY ^ 2) * q11EdgeS003G003082F04LogH2) = N3.frac (330229325259908404016162500607655495731164206123047947523196088885262334401774267963859027610208) (73483232354277412355498369255064919659078424689104006566262901562454243484653465626891761669140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (73483232354277412355498369255064919659078424689104006566262901562454243484653465626891761669140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (73483232354277412355498369255064919659078424689104006566262901562454243484653465626891761669140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 73483232354277412355498369255064919659078424689104006566262901562454243484653465626891761669140625 + (330229325259908404016162500607655495731164206123047947523196088885262334401774267963859027610208 : Int) * 3) * (73483232354277412355498369255064919659078424689104006566262901562454243484653465626891761669140625 : Int) = (24824640110019045855848952252295962048757305769157716802944163276370010162619596143594446250657083 : Int) * 3 * 73483232354277412355498369255064919659078424689104006566262901562454243484653465626891761669140625 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G003082F04LogY ^ 2) * q11EdgeS003G003082F04LogH2)) = N3.frac (24824640110019045855848952252295962048757305769157716802944163276370010162619596143594446250657083) (73483232354277412355498369255064919659078424689104006566262901562454243484653465626891761669140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (73483232354277412355498369255064919659078424689104006566262901562454243484653465626891761669140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (73483232354277412355498369255064919659078424689104006566262901562454243484653465626891761669140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (24824640110019045855848952252295962048757305769157716802944163276370010162619596143594446250657083 : Int) * 73483232354277412355498369255064919659078424689104006566262901562454243484653465626891761669140625 = (24824640110019045855848952252295962048757305769157716802944163276370010162619596143594446250657083 : Int) * 73483232354277412355498369255064919659078424689104006566262901562454243484653465626891761669140625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G003082F04LogY ^ 2) * q11EdgeS003G003082F04LogH2)) = q11EdgeS003G003082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082F04LogY ^ 2) 1 4 q11EdgeS003G003082F04LogH2 q11EdgeS003G003082F04LogH1 q11EdgeS003G003082F04LogH2_exact hBridge32
theorem q11EdgeS003G003082F04LogH0_exact : hsum (q11EdgeS003G003082F04LogY ^ 2) 0 6 = q11EdgeS003G003082F04LogH0 := by
  have hBridge1 : q11EdgeS003G003082F04LogY = N3.frac (-284679542567) (1914343712985) := rfl
  have hInt2 : (1914343712985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1914343712985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3664711851445196057610225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-284679542567 : Int) * (-284679542567 : Int) * (3664711851445196057610225 : Int) = (81042441956156364949489 : Int) * 1914343712985 * 1914343712985 := rfl
  have hBridge6 : (q11EdgeS003G003082F04LogY * q11EdgeS003G003082F04LogY) = N3.frac (81042441956156364949489) (3664711851445196057610225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F04LogY ^ 2) = (q11EdgeS003G003082F04LogY * q11EdgeS003G003082F04LogY) := pow_two q11EdgeS003G003082F04LogY
  have hBridge8 : (q11EdgeS003G003082F04LogY ^ 2) = N3.frac (81042441956156364949489) (3664711851445196057610225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082F04LogH0 = N3.frac (271306721946420198626813162135948531834170241212103873755371060746599498416971065366087453703366849146768704361283317971212) (269294872491221508945389135348430343065906504586485932959287158429683328151330639659325686922067095946102045093066962890625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082F04LogH1 = N3.frac (24824640110019045855848952252295962048757305769157716802944163276370010162619596143594446250657083) (73483232354277412355498369255064919659078424689104006566262901562454243484653465626891761669140625) := rfl
  have hInt19 : (3664711851445196057610225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (73483232354277412355498369255064919659078424689104006566262901562454243484653465626891761669140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (269294872491221508945389135348430343065906504586485932959287158429683328151330639659325686922067095946102045093066962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (81042441956156364949489 : Int) * (24824640110019045855848952252295962048757305769157716802944163276370010162619596143594446250657083 : Int) * (269294872491221508945389135348430343065906504586485932959287158429683328151330639659325686922067095946102045093066962890625 : Int) = (2011849455198689681424026787518188768263736625617940796083902316916170265640425706761766781299753200666659268216355080587 : Int) * 3664711851445196057610225 * 73483232354277412355498369255064919659078424689104006566262901562454243484653465626891761669140625 := rfl
  have hBridge23 : ((q11EdgeS003G003082F04LogY ^ 2) * q11EdgeS003G003082F04LogH1) = N3.frac (2011849455198689681424026787518188768263736625617940796083902316916170265640425706761766781299753200666659268216355080587) (269294872491221508945389135348430343065906504586485932959287158429683328151330639659325686922067095946102045093066962890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (269294872491221508945389135348430343065906504586485932959287158429683328151330639659325686922067095946102045093066962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (269294872491221508945389135348430343065906504586485932959287158429683328151330639659325686922067095946102045093066962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 269294872491221508945389135348430343065906504586485932959287158429683328151330639659325686922067095946102045093066962890625 + (2011849455198689681424026787518188768263736625617940796083902316916170265640425706761766781299753200666659268216355080587 : Int) * 1) * (269294872491221508945389135348430343065906504586485932959287158429683328151330639659325686922067095946102045093066962890625 : Int) = (271306721946420198626813162135948531834170241212103873755371060746599498416971065366087453703366849146768704361283317971212 : Int) * 1 * 269294872491221508945389135348430343065906504586485932959287158429683328151330639659325686922067095946102045093066962890625 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G003082F04LogY ^ 2) * q11EdgeS003G003082F04LogH1)) = N3.frac (271306721946420198626813162135948531834170241212103873755371060746599498416971065366087453703366849146768704361283317971212) (269294872491221508945389135348430343065906504586485932959287158429683328151330639659325686922067095946102045093066962890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (269294872491221508945389135348430343065906504586485932959287158429683328151330639659325686922067095946102045093066962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (269294872491221508945389135348430343065906504586485932959287158429683328151330639659325686922067095946102045093066962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (271306721946420198626813162135948531834170241212103873755371060746599498416971065366087453703366849146768704361283317971212 : Int) * 269294872491221508945389135348430343065906504586485932959287158429683328151330639659325686922067095946102045093066962890625 = (271306721946420198626813162135948531834170241212103873755371060746599498416971065366087453703366849146768704361283317971212 : Int) * 269294872491221508945389135348430343065906504586485932959287158429683328151330639659325686922067095946102045093066962890625 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G003082F04LogY ^ 2) * q11EdgeS003G003082F04LogH1)) = q11EdgeS003G003082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082F04LogY ^ 2) 0 5 q11EdgeS003G003082F04LogH1 q11EdgeS003G003082F04LogH0 q11EdgeS003G003082F04LogH1_exact hBridge32
theorem q11EdgeS003G003082F04LogP0_exact : (q11EdgeS003G003082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G003082F04LogP0 := by
  have hBridge1 : q11EdgeS003G003082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G003082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G003082F04LogP1_exact : (q11EdgeS003G003082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G003082F04LogP1 := by
  have hBridge1 : q11EdgeS003G003082F04LogP1 = N3.frac (81042441956156364949489) (3664711851445196057610225) := rfl
  have hBridge2 : q11EdgeS003G003082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G003082F04LogY = N3.frac (-284679542567) (1914343712985) := rfl
  have hInt4 : (1914343712985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1914343712985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3664711851445196057610225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-284679542567 : Int) * (-284679542567 : Int) * (3664711851445196057610225 : Int) = (81042441956156364949489 : Int) * 1914343712985 * 1914343712985 := rfl
  have hBridge8 : (q11EdgeS003G003082F04LogY * q11EdgeS003G003082F04LogY) = N3.frac (81042441956156364949489) (3664711851445196057610225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082F04LogY ^ 2) = (q11EdgeS003G003082F04LogY * q11EdgeS003G003082F04LogY) := pow_two q11EdgeS003G003082F04LogY
  have hBridge10 : (q11EdgeS003G003082F04LogY ^ 2) = N3.frac (81042441956156364949489) (3664711851445196057610225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3664711851445196057610225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3664711851445196057610225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (81042441956156364949489 : Int) * (3664711851445196057610225 : Int) = (81042441956156364949489 : Int) * 1 * 3664711851445196057610225 := rfl
  have hBridge15 : (q11EdgeS003G003082F04LogP0 * (q11EdgeS003G003082F04LogY ^ 2)) = N3.frac (81042441956156364949489) (3664711851445196057610225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3664711851445196057610225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3664711851445196057610225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (81042441956156364949489 : Int) * 3664711851445196057610225 = (81042441956156364949489 : Int) * 3664711851445196057610225 := rfl
  have hBridge19 : (q11EdgeS003G003082F04LogP0 * (q11EdgeS003G003082F04LogY ^ 2)) = q11EdgeS003G003082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082F04LogY ^ 2) 0 q11EdgeS003G003082F04LogP0 q11EdgeS003G003082F04LogP1 q11EdgeS003G003082F04LogP0_exact hBridge19
theorem q11EdgeS003G003082F04LogP2_exact : (q11EdgeS003G003082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G003082F04LogP2 := by
  have hBridge1 : q11EdgeS003G003082F04LogP2 = N3.frac (6567877398216973500621854758718396697521361121) (13430112954122876737883540122264636777138024550625) := rfl
  have hBridge2 : q11EdgeS003G003082F04LogP1 = N3.frac (81042441956156364949489) (3664711851445196057610225) := rfl
  have hBridge3 : q11EdgeS003G003082F04LogY = N3.frac (-284679542567) (1914343712985) := rfl
  have hInt4 : (1914343712985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1914343712985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3664711851445196057610225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-284679542567 : Int) * (-284679542567 : Int) * (3664711851445196057610225 : Int) = (81042441956156364949489 : Int) * 1914343712985 * 1914343712985 := rfl
  have hBridge8 : (q11EdgeS003G003082F04LogY * q11EdgeS003G003082F04LogY) = N3.frac (81042441956156364949489) (3664711851445196057610225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082F04LogY ^ 2) = (q11EdgeS003G003082F04LogY * q11EdgeS003G003082F04LogY) := pow_two q11EdgeS003G003082F04LogY
  have hBridge10 : (q11EdgeS003G003082F04LogY ^ 2) = N3.frac (81042441956156364949489) (3664711851445196057610225) := hBridge9.trans hBridge8
  have hInt11 : (3664711851445196057610225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3664711851445196057610225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13430112954122876737883540122264636777138024550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (81042441956156364949489 : Int) * (81042441956156364949489 : Int) * (13430112954122876737883540122264636777138024550625 : Int) = (6567877398216973500621854758718396697521361121 : Int) * 3664711851445196057610225 * 3664711851445196057610225 := rfl
  have hBridge15 : (q11EdgeS003G003082F04LogP1 * (q11EdgeS003G003082F04LogY ^ 2)) = N3.frac (6567877398216973500621854758718396697521361121) (13430112954122876737883540122264636777138024550625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13430112954122876737883540122264636777138024550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13430112954122876737883540122264636777138024550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6567877398216973500621854758718396697521361121 : Int) * 13430112954122876737883540122264636777138024550625 = (6567877398216973500621854758718396697521361121 : Int) * 13430112954122876737883540122264636777138024550625 := rfl
  have hBridge19 : (q11EdgeS003G003082F04LogP1 * (q11EdgeS003G003082F04LogY ^ 2)) = q11EdgeS003G003082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082F04LogY ^ 2) 1 q11EdgeS003G003082F04LogP1 q11EdgeS003G003082F04LogP2 q11EdgeS003G003082F04LogP1_exact hBridge19
theorem q11EdgeS003G003082F04LogP3_exact : (q11EdgeS003G003082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G003082F04LogP3 := by
  have hBridge1 : q11EdgeS003G003082F04LogP3 = N3.frac (532276822820150358635758935988585237137693494100740584719183693417169) (49217494109221759031969547438529610400396661908232361208911497917030140625) := rfl
  have hBridge2 : q11EdgeS003G003082F04LogP2 = N3.frac (6567877398216973500621854758718396697521361121) (13430112954122876737883540122264636777138024550625) := rfl
  have hBridge3 : q11EdgeS003G003082F04LogY = N3.frac (-284679542567) (1914343712985) := rfl
  have hInt4 : (1914343712985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1914343712985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3664711851445196057610225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-284679542567 : Int) * (-284679542567 : Int) * (3664711851445196057610225 : Int) = (81042441956156364949489 : Int) * 1914343712985 * 1914343712985 := rfl
  have hBridge8 : (q11EdgeS003G003082F04LogY * q11EdgeS003G003082F04LogY) = N3.frac (81042441956156364949489) (3664711851445196057610225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082F04LogY ^ 2) = (q11EdgeS003G003082F04LogY * q11EdgeS003G003082F04LogY) := pow_two q11EdgeS003G003082F04LogY
  have hBridge10 : (q11EdgeS003G003082F04LogY ^ 2) = N3.frac (81042441956156364949489) (3664711851445196057610225) := hBridge9.trans hBridge8
  have hInt11 : (13430112954122876737883540122264636777138024550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3664711851445196057610225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49217494109221759031969547438529610400396661908232361208911497917030140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6567877398216973500621854758718396697521361121 : Int) * (81042441956156364949489 : Int) * (49217494109221759031969547438529610400396661908232361208911497917030140625 : Int) = (532276822820150358635758935988585237137693494100740584719183693417169 : Int) * 13430112954122876737883540122264636777138024550625 * 3664711851445196057610225 := rfl
  have hBridge15 : (q11EdgeS003G003082F04LogP2 * (q11EdgeS003G003082F04LogY ^ 2)) = N3.frac (532276822820150358635758935988585237137693494100740584719183693417169) (49217494109221759031969547438529610400396661908232361208911497917030140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49217494109221759031969547438529610400396661908232361208911497917030140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49217494109221759031969547438529610400396661908232361208911497917030140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (532276822820150358635758935988585237137693494100740584719183693417169 : Int) * 49217494109221759031969547438529610400396661908232361208911497917030140625 = (532276822820150358635758935988585237137693494100740584719183693417169 : Int) * 49217494109221759031969547438529610400396661908232361208911497917030140625 := rfl
  have hBridge19 : (q11EdgeS003G003082F04LogP2 * (q11EdgeS003G003082F04LogY ^ 2)) = q11EdgeS003G003082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082F04LogY ^ 2) 2 q11EdgeS003G003082F04LogP2 q11EdgeS003G003082F04LogP3 q11EdgeS003G003082F04LogP2_exact hBridge19
theorem q11EdgeS003G003082F04LogP4_exact : (q11EdgeS003G003082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G003082F04LogP4 := by
  have hBridge1 : q11EdgeS003G003082F04LogP4 = N3.frac (43137013518009361105445515129222704240265056090263703783860971254469725459813052092490376641) (180367933960499103054405088171522984617737951509618925208099849289660415825967597447825233187890625) := rfl
  have hBridge2 : q11EdgeS003G003082F04LogP3 = N3.frac (532276822820150358635758935988585237137693494100740584719183693417169) (49217494109221759031969547438529610400396661908232361208911497917030140625) := rfl
  have hBridge3 : q11EdgeS003G003082F04LogY = N3.frac (-284679542567) (1914343712985) := rfl
  have hInt4 : (1914343712985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1914343712985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3664711851445196057610225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-284679542567 : Int) * (-284679542567 : Int) * (3664711851445196057610225 : Int) = (81042441956156364949489 : Int) * 1914343712985 * 1914343712985 := rfl
  have hBridge8 : (q11EdgeS003G003082F04LogY * q11EdgeS003G003082F04LogY) = N3.frac (81042441956156364949489) (3664711851445196057610225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082F04LogY ^ 2) = (q11EdgeS003G003082F04LogY * q11EdgeS003G003082F04LogY) := pow_two q11EdgeS003G003082F04LogY
  have hBridge10 : (q11EdgeS003G003082F04LogY ^ 2) = N3.frac (81042441956156364949489) (3664711851445196057610225) := hBridge9.trans hBridge8
  have hInt11 : (49217494109221759031969547438529610400396661908232361208911497917030140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3664711851445196057610225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (180367933960499103054405088171522984617737951509618925208099849289660415825967597447825233187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (532276822820150358635758935988585237137693494100740584719183693417169 : Int) * (81042441956156364949489 : Int) * (180367933960499103054405088171522984617737951509618925208099849289660415825967597447825233187890625 : Int) = (43137013518009361105445515129222704240265056090263703783860971254469725459813052092490376641 : Int) * 49217494109221759031969547438529610400396661908232361208911497917030140625 * 3664711851445196057610225 := rfl
  have hBridge15 : (q11EdgeS003G003082F04LogP3 * (q11EdgeS003G003082F04LogY ^ 2)) = N3.frac (43137013518009361105445515129222704240265056090263703783860971254469725459813052092490376641) (180367933960499103054405088171522984617737951509618925208099849289660415825967597447825233187890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (180367933960499103054405088171522984617737951509618925208099849289660415825967597447825233187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (180367933960499103054405088171522984617737951509618925208099849289660415825967597447825233187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (43137013518009361105445515129222704240265056090263703783860971254469725459813052092490376641 : Int) * 180367933960499103054405088171522984617737951509618925208099849289660415825967597447825233187890625 = (43137013518009361105445515129222704240265056090263703783860971254469725459813052092490376641 : Int) * 180367933960499103054405088171522984617737951509618925208099849289660415825967597447825233187890625 := rfl
  have hBridge19 : (q11EdgeS003G003082F04LogP3 * (q11EdgeS003G003082F04LogY ^ 2)) = q11EdgeS003G003082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082F04LogY ^ 2) 3 q11EdgeS003G003082F04LogP3 q11EdgeS003G003082F04LogP4 q11EdgeS003G003082F04LogP3_exact hBridge19
theorem q11EdgeS003G003082F04LogP5_exact : (q11EdgeS003G003082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G003082F04LogP5 := by
  have hBridge1 : q11EdgeS003G003082F04LogP5 = N3.frac (3495928914195206124992561999321632996965058379706641542252656168331000710079758324403859057606645933295688550486449) (660996505205725521956864241309783569343588693075920017263704843418313623644175206436526686081437417322250474319346181640625) := rfl
  have hBridge2 : q11EdgeS003G003082F04LogP4 = N3.frac (43137013518009361105445515129222704240265056090263703783860971254469725459813052092490376641) (180367933960499103054405088171522984617737951509618925208099849289660415825967597447825233187890625) := rfl
  have hBridge3 : q11EdgeS003G003082F04LogY = N3.frac (-284679542567) (1914343712985) := rfl
  have hInt4 : (1914343712985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1914343712985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3664711851445196057610225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-284679542567 : Int) * (-284679542567 : Int) * (3664711851445196057610225 : Int) = (81042441956156364949489 : Int) * 1914343712985 * 1914343712985 := rfl
  have hBridge8 : (q11EdgeS003G003082F04LogY * q11EdgeS003G003082F04LogY) = N3.frac (81042441956156364949489) (3664711851445196057610225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082F04LogY ^ 2) = (q11EdgeS003G003082F04LogY * q11EdgeS003G003082F04LogY) := pow_two q11EdgeS003G003082F04LogY
  have hBridge10 : (q11EdgeS003G003082F04LogY ^ 2) = N3.frac (81042441956156364949489) (3664711851445196057610225) := hBridge9.trans hBridge8
  have hInt11 : (180367933960499103054405088171522984617737951509618925208099849289660415825967597447825233187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3664711851445196057610225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (660996505205725521956864241309783569343588693075920017263704843418313623644175206436526686081437417322250474319346181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (43137013518009361105445515129222704240265056090263703783860971254469725459813052092490376641 : Int) * (81042441956156364949489 : Int) * (660996505205725521956864241309783569343588693075920017263704843418313623644175206436526686081437417322250474319346181640625 : Int) = (3495928914195206124992561999321632996965058379706641542252656168331000710079758324403859057606645933295688550486449 : Int) * 180367933960499103054405088171522984617737951509618925208099849289660415825967597447825233187890625 * 3664711851445196057610225 := rfl
  have hBridge15 : (q11EdgeS003G003082F04LogP4 * (q11EdgeS003G003082F04LogY ^ 2)) = N3.frac (3495928914195206124992561999321632996965058379706641542252656168331000710079758324403859057606645933295688550486449) (660996505205725521956864241309783569343588693075920017263704843418313623644175206436526686081437417322250474319346181640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (660996505205725521956864241309783569343588693075920017263704843418313623644175206436526686081437417322250474319346181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (660996505205725521956864241309783569343588693075920017263704843418313623644175206436526686081437417322250474319346181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3495928914195206124992561999321632996965058379706641542252656168331000710079758324403859057606645933295688550486449 : Int) * 660996505205725521956864241309783569343588693075920017263704843418313623644175206436526686081437417322250474319346181640625 = (3495928914195206124992561999321632996965058379706641542252656168331000710079758324403859057606645933295688550486449 : Int) * 660996505205725521956864241309783569343588693075920017263704843418313623644175206436526686081437417322250474319346181640625 := rfl
  have hBridge19 : (q11EdgeS003G003082F04LogP4 * (q11EdgeS003G003082F04LogY ^ 2)) = q11EdgeS003G003082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082F04LogY ^ 2) 4 q11EdgeS003G003082F04LogP4 q11EdgeS003G003082F04LogP5 q11EdgeS003G003082F04LogP4_exact hBridge19
theorem q11EdgeS003G003082F04LogP6_exact : (q11EdgeS003G003082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G003082F04LogP6 := by
  have hBridge1 : q11EdgeS003G003082F04LogP6 = N3.frac (283318616111513737586250654782575158909199695893362342539549974196182656083070759343472010522048200026538625470442306250552533224263974561) (2422361726391278551580206664514714349770069416633340172984297935406619905039942601059020029671369971142146215326653667948820035122810064707275390625) := rfl
  have hBridge2 : q11EdgeS003G003082F04LogP5 = N3.frac (3495928914195206124992561999321632996965058379706641542252656168331000710079758324403859057606645933295688550486449) (660996505205725521956864241309783569343588693075920017263704843418313623644175206436526686081437417322250474319346181640625) := rfl
  have hBridge3 : q11EdgeS003G003082F04LogY = N3.frac (-284679542567) (1914343712985) := rfl
  have hInt4 : (1914343712985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1914343712985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3664711851445196057610225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-284679542567 : Int) * (-284679542567 : Int) * (3664711851445196057610225 : Int) = (81042441956156364949489 : Int) * 1914343712985 * 1914343712985 := rfl
  have hBridge8 : (q11EdgeS003G003082F04LogY * q11EdgeS003G003082F04LogY) = N3.frac (81042441956156364949489) (3664711851445196057610225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082F04LogY ^ 2) = (q11EdgeS003G003082F04LogY * q11EdgeS003G003082F04LogY) := pow_two q11EdgeS003G003082F04LogY
  have hBridge10 : (q11EdgeS003G003082F04LogY ^ 2) = N3.frac (81042441956156364949489) (3664711851445196057610225) := hBridge9.trans hBridge8
  have hInt11 : (660996505205725521956864241309783569343588693075920017263704843418313623644175206436526686081437417322250474319346181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3664711851445196057610225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2422361726391278551580206664514714349770069416633340172984297935406619905039942601059020029671369971142146215326653667948820035122810064707275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3495928914195206124992561999321632996965058379706641542252656168331000710079758324403859057606645933295688550486449 : Int) * (81042441956156364949489 : Int) * (2422361726391278551580206664514714349770069416633340172984297935406619905039942601059020029671369971142146215326653667948820035122810064707275390625 : Int) = (283318616111513737586250654782575158909199695893362342539549974196182656083070759343472010522048200026538625470442306250552533224263974561 : Int) * 660996505205725521956864241309783569343588693075920017263704843418313623644175206436526686081437417322250474319346181640625 * 3664711851445196057610225 := rfl
  have hBridge15 : (q11EdgeS003G003082F04LogP5 * (q11EdgeS003G003082F04LogY ^ 2)) = N3.frac (283318616111513737586250654782575158909199695893362342539549974196182656083070759343472010522048200026538625470442306250552533224263974561) (2422361726391278551580206664514714349770069416633340172984297935406619905039942601059020029671369971142146215326653667948820035122810064707275390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2422361726391278551580206664514714349770069416633340172984297935406619905039942601059020029671369971142146215326653667948820035122810064707275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2422361726391278551580206664514714349770069416633340172984297935406619905039942601059020029671369971142146215326653667948820035122810064707275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (283318616111513737586250654782575158909199695893362342539549974196182656083070759343472010522048200026538625470442306250552533224263974561 : Int) * 2422361726391278551580206664514714349770069416633340172984297935406619905039942601059020029671369971142146215326653667948820035122810064707275390625 = (283318616111513737586250654782575158909199695893362342539549974196182656083070759343472010522048200026538625470442306250552533224263974561 : Int) * 2422361726391278551580206664514714349770069416633340172984297935406619905039942601059020029671369971142146215326653667948820035122810064707275390625 := rfl
  have hBridge19 : (q11EdgeS003G003082F04LogP5 * (q11EdgeS003G003082F04LogY ^ 2)) = q11EdgeS003G003082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082F04LogY ^ 2) 5 q11EdgeS003G003082F04LogP5 q11EdgeS003G003082F04LogP6 q11EdgeS003G003082F04LogP5_exact hBridge19
def q11EdgeS003G003082F04LogPositive : QI := ⟨((530410423495 : Rat) / 137438953472), ((530410423505 : Rat) / 137438953472)⟩
theorem q11EdgeS003G003082F04LogPositive_exact : logPos q11EdgeS003G003082F04LogArgument q11EdgeS003G003082F04LogK = q11EdgeS003G003082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G003082F04LogArgument q11EdgeS003G003082F04LogK q11EdgeS003G003082F04LogDown q11EdgeS003G003082F04LogUp q11EdgeS003G003082F04LogY q11EdgeS003G003082F04LogH0 q11EdgeS003G003082F04LogP6 q11EdgeS003G003082F04LogPositive
    q11EdgeS003G003082F04LogDown_exact q11EdgeS003G003082F04LogUp_exact q11EdgeS003G003082F04LogY_exact q11EdgeS003G003082F04LogH0_exact q11EdgeS003G003082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082F04LogDown = N3.frac (814832085209) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G003082F04LogUp = N3.frac (407416042605) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G003082F04LogY = N3.frac (-284679542567) (1914343712985) := rfl
  have hBridge7 : q11EdgeS003G003082F04LogH0 = N3.frac (271306721946420198626813162135948531834170241212103873755371060746599498416971065366087453703366849146768704361283317971212) (269294872491221508945389135348430343065906504586485932959287158429683328151330639659325686922067095946102045093066962890625) := rfl
  have hBridge8 : q11EdgeS003G003082F04LogP6 = N3.frac (283318616111513737586250654782575158909199695893362342539549974196182656083070759343472010522048200026538625470442306250552533224263974561) (2422361726391278551580206664514714349770069416633340172984297935406619905039942601059020029671369971142146215326653667948820035122810064707275390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (814832085209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 814832085208 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G003082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1914343712985 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1914343712984 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-284679542567 : Int) * 1 < (0 : Int) * 1914343712985 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 284679542566 rfl
  have hBridge16 : q11EdgeS003G003082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G003082F04LogY) = N3.frac (284679542567) (1914343712985) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-284679542567) (1914343712985))
  have hInt18 : (1914343712985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (269294872491221508945389135348430343065906504586485932959287158429683328151330639659325686922067095946102045093066962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (515522946092667120252610628958592854636424806554956412954753567707109924450970472693828630983775580784757230441163709621276270947265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-284679542567 : Int) * (271306721946420198626813162135948531834170241212103873755371060746599498416971065366087453703366849146768704361283317971212 : Int) * (515522946092667120252610628958592854636424806554956412954753567707109924450970472693828630983775580784757230441163709621276270947265625 : Int) = (-77235473499059162028250452537836632709206821768265782404367750032691514710094963518092432714792264722894209003721392865132642634581204 : Int) * 1914343712985 * 269294872491221508945389135348430343065906504586485932959287158429683328151330639659325686922067095946102045093066962890625 := rfl
  have hBridge22 : (q11EdgeS003G003082F04LogY * q11EdgeS003G003082F04LogH0) = N3.frac (-77235473499059162028250452537836632709206821768265782404367750032691514710094963518092432714792264722894209003721392865132642634581204) (515522946092667120252610628958592854636424806554956412954753567707109924450970472693828630983775580784757230441163709621276270947265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (515522946092667120252610628958592854636424806554956412954753567707109924450970472693828630983775580784757230441163709621276270947265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (515522946092667120252610628958592854636424806554956412954753567707109924450970472693828630983775580784757230441163709621276270947265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-77235473499059162028250452537836632709206821768265782404367750032691514710094963518092432714792264722894209003721392865132642634581204 : Int) * (515522946092667120252610628958592854636424806554956412954753567707109924450970472693828630983775580784757230441163709621276270947265625 : Int) = (-154470946998118324056500905075673265418413643536531564808735500065383029420189927036184865429584529445788418007442785730265285269162408 : Int) * 1 * 515522946092667120252610628958592854636424806554956412954753567707109924450970472693828630983775580784757230441163709621276270947265625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G003082F04LogY * q11EdgeS003G003082F04LogH0)) = N3.frac (-154470946998118324056500905075673265418413643536531564808735500065383029420189927036184865429584529445788418007442785730265285269162408) (515522946092667120252610628958592854636424806554956412954753567707109924450970472693828630983775580784757230441163709621276270947265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1914343712985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2422361726391278551580206664514714349770069416633340172984297935406619905039942601059020029671369971142146215326653667948820035122810064707275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4637232941492634847353445665180740511505494668059061345093323097769778444762771833642602996726575259907888487070191497336313434986558329738653678431978759765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (284679542567 : Int) * (283318616111513737586250654782575158909199695893362342539549974196182656083070759343472010522048200026538625470442306250552533224263974561 : Int) * (4637232941492634847353445665180740511505494668059061345093323097769778444762771833642602996726575259907888487070191497336313434986558329738653678431978759765625 : Int) = (80655014035341207077990311112107727080568304114977900085742651760205932051307663722592953192984492451480733159282450922571820049286537903282804638087 : Int) * 1914343712985 * 2422361726391278551580206664514714349770069416633340172984297935406619905039942601059020029671369971142146215326653667948820035122810064707275390625 := rfl
  have hBridge32 : ((-q11EdgeS003G003082F04LogY) * q11EdgeS003G003082F04LogP6) = N3.frac (80655014035341207077990311112107727080568304114977900085742651760205932051307663722592953192984492451480733159282450922571820049286537903282804638087) (4637232941492634847353445665180740511505494668059061345093323097769778444762771833642602996726575259907888487070191497336313434986558329738653678431978759765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1914343712985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1914343712985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3664711851445196057610225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-284679542567 : Int) * (-284679542567 : Int) * (3664711851445196057610225 : Int) = (81042441956156364949489 : Int) * 1914343712985 * 1914343712985 := rfl
  have hBridge37 : (q11EdgeS003G003082F04LogY * q11EdgeS003G003082F04LogY) = N3.frac (81042441956156364949489) (3664711851445196057610225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G003082F04LogY ^ 2) = (q11EdgeS003G003082F04LogY * q11EdgeS003G003082F04LogY) := pow_two q11EdgeS003G003082F04LogY
  have hBridge39 : (q11EdgeS003G003082F04LogY ^ 2) = N3.frac (81042441956156364949489) (3664711851445196057610225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3664711851445196057610225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3664711851445196057610225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3664711851445196057610225 - (81042441956156364949489 : Int) * 1) * (3664711851445196057610225 : Int) = (3583669409489039692660736 : Int) * 1 * 3664711851445196057610225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G003082F04LogY ^ 2)) = N3.frac (3583669409489039692660736) (3664711851445196057610225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4637232941492634847353445665180740511505494668059061345093323097769778444762771833642602996726575259907888487070191497336313434986558329738653678431978759765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3664711851445196057610225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4534683901695716124729567676852244227243757391736664912707507955936901695158450953540498834678556971764218825670239165230707572464450985600755538329600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3583669409489039692660736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (80655014035341207077990311112107727080568304114977900085742651760205932051307663722592953192984492451480733159282450922571820049286537903282804638087 : Int) * 3664711851445196057610225 * (4534683901695716124729567676852244227243757391736664912707507955936901695158450953540498834678556971764218825670239165230707572464450985600755538329600000000000 : Int) = (80655014035341207077990311112107727080568304114977900085742651760205932051307663722592953192984492451480733159282450922571820049286537903282804638087 : Int) * 4637232941492634847353445665180740511505494668059061345093323097769778444762771833642602996726575259907888487070191497336313434986558329738653678431978759765625 * (3583669409489039692660736 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G003082F04LogY) * q11EdgeS003G003082F04LogP6) / ((1 : Rat) - (q11EdgeS003G003082F04LogY ^ 2))) = N3.frac (80655014035341207077990311112107727080568304114977900085742651760205932051307663722592953192984492451480733159282450922571820049286537903282804638087) (4534683901695716124729567676852244227243757391736664912707507955936901695158450953540498834678556971764218825670239165230707572464450985600755538329600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4534683901695716124729567676852244227243757391736664912707507955936901695158450953540498834678556971764218825670239165230707572464450985600755538329600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2267341950847858062364783838426122113621878695868332456353753977968450847579225476770249417339278485882109412835119582615353786232225492800377769164800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (80655014035341207077990311112107727080568304114977900085742651760205932051307663722592953192984492451480733159282450922571820049286537903282804638087 : Int) * (2267341950847858062364783838426122113621878695868332456353753977968450847579225476770249417339278485882109412835119582615353786232225492800377769164800000000000 : Int) = (80655014035341207077990311112107727080568304114977900085742651760205932051307663722592953192984492451480733159282450922571820049286537903282804638087 : Int) * 1 * 4534683901695716124729567676852244227243757391736664912707507955936901695158450953540498834678556971764218825670239165230707572464450985600755538329600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G003082F04LogY) * q11EdgeS003G003082F04LogP6) / ((1 : Rat) - (q11EdgeS003G003082F04LogY ^ 2)))) = N3.frac (80655014035341207077990311112107727080568304114977900085742651760205932051307663722592953192984492451480733159282450922571820049286537903282804638087) (2267341950847858062364783838426122113621878695868332456353753977968450847579225476770249417339278485882109412835119582615353786232225492800377769164800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS003G003082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS003G003082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G003082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G003082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((407416042605 : Int) * 1099511627776 - (814832085209 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G003082F04LogUp - q11EdgeS003G003082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (814832085209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (814832085209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (814832085209 : Int) = (1 : Int) * 1099511627776 * (814832085209 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G003082F04LogUp - q11EdgeS003G003082F04LogDown) / q11EdgeS003G003082F04LogDown) = N3.frac (1) (814832085209) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (515522946092667120252610628958592854636424806554956412954753567707109924450970472693828630983775580784757230441163709621276270947265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2267341950847858062364783838426122113621878695868332456353753977968450847579225476770249417339278485882109412835119582615353786232225492800377769164800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (4988152291865287737202524444537468649968133130910331403978258751530591864674296048894548718146412668940640708237263081753778329710896084160831092162560000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-154470946998118324056500905075673265418413643536531564808735500065383029420189927036184865429584529445788418007442785730265285269162408 : Int) * 2267341950847858062364783838426122113621878695868332456353753977968450847579225476770249417339278485882109412835119582615353786232225492800377769164800000000000 - (80655014035341207077990311112107727080568304114977900085742651760205932051307663722592953192984492451480733159282450922571820049286537903282804638087 : Int) * 515522946092667120252610628958592854636424806554956412954753567707109924450970472693828630983775580784757230441163709621276270947265625) * (4988152291865287737202524444537468649968133130910331403978258751530591864674296048894548718146412668940640708237263081753778329710896084160831092162560000000000 : Int) = (-1494646580189731526784980663155056561001481326190642211697111708412395195595478502474944116554314259664101907516717924082546378833433212113056826298761967996969 : Int) * 515522946092667120252610628958592854636424806554956412954753567707109924450970472693828630983775580784757230441163709621276270947265625 * 2267341950847858062364783838426122113621878695868332456353753977968450847579225476770249417339278485882109412835119582615353786232225492800377769164800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G003082F04LogY * q11EdgeS003G003082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G003082F04LogY) * q11EdgeS003G003082F04LogP6) / ((1 : Rat) - (q11EdgeS003G003082F04LogY ^ 2))))) = N3.frac (-1494646580189731526784980663155056561001481326190642211697111708412395195595478502474944116554314259664101907516717924082546378833433212113056826298761967996969) (4988152291865287737202524444537468649968133130910331403978258751530591864674296048894548718146412668940640708237263081753778329710896084160831092162560000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G003082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4988152291865287737202524444537468649968133130910331403978258751530591864674296048894548718146412668940640708237263081753778329710896084160831092162560000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (243562123626234752793092013893431086424225250532731025584875915602079680892299611762429136628242806100617222081897611413758707505414847859415580672000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1494646580189731526784980663155056561001481326190642211697111708412395195595478502474944116554314259664101907516717924082546378833433212113056826298761967996969 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 4988152291865287737202524444537468649968133130910331403978258751530591864674296048894548718146412668940640708237263081753778329710896084160831092162560000000000) * (243562123626234752793092013893431086424225250532731025584875915602079680892299611762429136628242806100617222081897611413758707505414847859415580672000000000000000000000 : Int) = (939965605647978034849796981789835948531331236478409252957291025902627741258994792491240107896972764092442033498128281934215860568504689793674927424055217658440586776219 : Int) * 4988152291865287737202524444537468649968133130910331403978258751530591864674296048894548718146412668940640708237263081753778329710896084160831092162560000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G003082F04LogY * q11EdgeS003G003082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G003082F04LogY) * q11EdgeS003G003082F04LogP6) / ((1 : Rat) - (q11EdgeS003G003082F04LogY ^ 2))))) + ((q11EdgeS003G003082F04LogK : Rat) * L2.lo)) = N3.frac (939965605647978034849796981789835948531331236478409252957291025902627741258994792491240107896972764092442033498128281934215860568504689793674927424055217658440586776219) (243562123626234752793092013893431086424225250532731025584875915602079680892299611762429136628242806100617222081897611413758707505414847859415580672000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (515522946092667120252610628958592854636424806554956412954753567707109924450970472693828630983775580784757230441163709621276270947265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2267341950847858062364783838426122113621878695868332456353753977968450847579225476770249417339278485882109412835119582615353786232225492800377769164800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (24940761459326438686012622222687343249840665654551657019891293757652959323371480244472743590732063344703203541186315408768891648554480420804155460812800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-154470946998118324056500905075673265418413643536531564808735500065383029420189927036184865429584529445788418007442785730265285269162408 : Int) * 2267341950847858062364783838426122113621878695868332456353753977968450847579225476770249417339278485882109412835119582615353786232225492800377769164800000000000 + (80655014035341207077990311112107727080568304114977900085742651760205932051307663722592953192984492451480733159282450922571820049286537903282804638087 : Int) * 515522946092667120252610628958592854636424806554956412954753567707109924450970472693828630983775580784757230441163709621276270947265625) * (24940761459326438686012622222687343249840665654551657019891293757652959323371480244472743590732063344703203541186315408768891648554480420804155460812800000000000 : Int) = (-7473232899174247325147396760059495960541036635180708367956044740175637639252862007245951980874526328074850703651013490908517973870586019480980297621588137946931 : Int) * 515522946092667120252610628958592854636424806554956412954753567707109924450970472693828630983775580784757230441163709621276270947265625 * 2267341950847858062364783838426122113621878695868332456353753977968450847579225476770249417339278485882109412835119582615353786232225492800377769164800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G003082F04LogY * q11EdgeS003G003082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G003082F04LogY) * q11EdgeS003G003082F04LogP6) / ((1 : Rat) - (q11EdgeS003G003082F04LogY ^ 2))))) = N3.frac (-7473232899174247325147396760059495960541036635180708367956044740175637639252862007245951980874526328074850703651013490908517973870586019480980297621588137946931) (24940761459326438686012622222687343249840665654551657019891293757652959323371480244472743590732063344703203541186315408768891648554480420804155460812800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (24940761459326438686012622222687343249840665654551657019891293757652959323371480244472743590732063344703203541186315408768891648554480420804155460812800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (814832085209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (24940761459326438686012622222687343249840665654551657019891293757652959323371480244472743590732063344703203541186315408768891648554480420804155460812800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7473232899174247325147396760059495960541036635180708367956044740175637639252862007245951980874526328074850703651013490908517973870586019480980297621588137946931 : Int) * 814832085209 + (1 : Int) * 24940761459326438686012622222687343249840665654551657019891293757652959323371480244472743590732063344703203541186315408768891648554480420804155460812800000000000) * (24940761459326438686012622222687343249840665654551657019891293757652959323371480244472743590732063344703203541186315408768891648554480420804155460812800000000000 : Int) = (-7473232899143638857572228473745877799097208429142306516619366373993572637203266262749702830787663129477832208928967367572225103626671063962781410402388137946931 : Int) * 24940761459326438686012622222687343249840665654551657019891293757652959323371480244472743590732063344703203541186315408768891648554480420804155460812800000000000 * 814832085209 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G003082F04LogY * q11EdgeS003G003082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G003082F04LogY) * q11EdgeS003G003082F04LogP6) / ((1 : Rat) - (q11EdgeS003G003082F04LogY ^ 2))))) + ((q11EdgeS003G003082F04LogUp - q11EdgeS003G003082F04LogDown) / q11EdgeS003G003082F04LogDown)) = N3.frac (-7473232899143638857572228473745877799097208429142306516619366373993572637203266262749702830787663129477832208928967367572225103626671063962781410402388137946931) (24940761459326438686012622222687343249840665654551657019891293757652959323371480244472743590732063344703203541186315408768891648554480420804155460812800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G003082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (24940761459326438686012622222687343249840665654551657019891293757652959323371480244472743590732063344703203541186315408768891648554480420804155460812800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (243562123626234752793092013893431086424225250532731025584875915602079680892299611762429136628242806100617222081897611413758707505414847859415580672000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7473232899143638857572228473745877799097208429142306516619366373993572637203266262749702830787663129477832208928967367572225103626671063962781410402388137946931 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 24940761459326438686012622222687343249840665654551657019891293757652959323371480244472743590732063344703203541186315408768891648554480420804155460812800000000000) * (243562123626234752793092013893431086424225250532731025584875915602079680892299611762429136628242806100617222081897611413758707505414847859415580672000000000000000000000 : Int) = (939965605665605171339077444785786765308931567876329454142498410297117128787251374641346899966544414974370879105540534208715138027368096913353795304746121804561084166501 : Int) * 24940761459326438686012622222687343249840665654551657019891293757652959323371480244472743590732063344703203541186315408768891648554480420804155460812800000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G003082F04LogY * q11EdgeS003G003082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G003082F04LogY) * q11EdgeS003G003082F04LogP6) / ((1 : Rat) - (q11EdgeS003G003082F04LogY ^ 2))))) + ((q11EdgeS003G003082F04LogUp - q11EdgeS003G003082F04LogDown) / q11EdgeS003G003082F04LogDown)) + ((q11EdgeS003G003082F04LogK : Rat) * L2.hi)) = N3.frac (939965605665605171339077444785786765308931567876329454142498410297117128787251374641346899966544414974370879105540534208715138027368096913353795304746121804561084166501) (243562123626234752793092013893431086424225250532731025584875915602079680892299611762429136628242806100617222081897611413758707505414847859415580672000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (243562123626234752793092013893431086424225250532731025584875915602079680892299611762429136628242806100617222081897611413758707505414847859415580672000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4243283387960 : Int) * 243562123626234752793092013893431086424225250532731025584875915602079680892299611762429136628242806100617222081897611413758707505414847859415580672000000000000000000000 ≤ (939965605647978034849796981789835948531331236478409252957291025902627741258994792491240107896972764092442033498128281934215860568504689793674927424055217658440586776219 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 265770629381513136702910714881457903846482973482005355515908898747418877779743350530657894580827652325573146320862305848563144554101526761477417988752105132936658944 rfl
  have hInt115 : (939965605647978034849796981789835948531331236478409252957291025902627741258994792491240107896972764092442033498128281934215860568504689793674927424055217658440586776219 : Int) * 1099511627776 < ((4243283387960 : Int)+1) * 243562123626234752793092013893431086424225250532731025584875915602079680892299611762429136628242806100617222081897611413758707505414847859415580672000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 243296352996853239656389103178549628520378767559249020229360006703332262014519868411898478733661978448291648935576749107910144360860746332654103254011247894867063341055 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G003082F04LogY * q11EdgeS003G003082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G003082F04LogY) * q11EdgeS003G003082F04LogP6) / ((1 : Rat) - (q11EdgeS003G003082F04LogY ^ 2))))) + ((q11EdgeS003G003082F04LogK : Rat) * L2.lo))) = N3.frac (4243283387960) 1099511627776 := root129_rdn_cert (4243283387960 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (243562123626234752793092013893431086424225250532731025584875915602079680892299611762429136628242806100617222081897611413758707505414847859415580672000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4243283388040 : Int)-1) * 243562123626234752793092013893431086424225250532731025584875915602079680892299611762429136628242806100617222081897611413758707505414847859415580672000000000000000000000 < (939965605665605171339077444785786765308931567876329454142498410297117128787251374641346899966544414974370879105540534208715138027368096913353795304746121804561084166501 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140099538515323886155250065109896980874333676988506651870685181885120463636295334766922564516570162117997978097468494749680311216280786520229981548124193132854720331775 rfl
  have hInt119 : (939965605665605171339077444785786765308931567876329454142498410297117128787251374641346899966544414974370879105540534208715138027368096913353795304746121804561084166501 : Int) * 1099511627776 ≤ (4243283388040 : Int) * 243562123626234752793092013893431086424225250532731025584875915602079680892299611762429136628242806100617222081897611413758707505414847859415580672000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 103462585110910866637841948783534105549891573544224373714190733716959217256004276995506572111672643982619243984429116664078396289134061339185599123875806867145279668224 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G003082F04LogY * q11EdgeS003G003082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G003082F04LogY) * q11EdgeS003G003082F04LogP6) / ((1 : Rat) - (q11EdgeS003G003082F04LogY ^ 2))))) + ((q11EdgeS003G003082F04LogUp - q11EdgeS003G003082F04LogDown) / q11EdgeS003G003082F04LogDown)) + ((q11EdgeS003G003082F04LogK : Rat) * L2.hi))) = N3.frac (4243283388040) 1099511627776 := root129_rup_cert (4243283388040 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G003082F04LogPositive.lo = N3.frac (530410423495) (137438953472) := rfl
  have hBridge122 : q11EdgeS003G003082F04LogPositive.hi = N3.frac (530410423505) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4243283387960 : Int) * 137438953472 = (530410423495 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G003082F04LogY * q11EdgeS003G003082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G003082F04LogY) * q11EdgeS003G003082F04LogP6) / ((1 : Rat) - (q11EdgeS003G003082F04LogY ^ 2))))) + ((q11EdgeS003G003082F04LogK : Rat) * L2.lo))) = q11EdgeS003G003082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4243283388040 : Int) * 137438953472 = (530410423505 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G003082F04LogY * q11EdgeS003G003082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G003082F04LogY) * q11EdgeS003G003082F04LogP6) / ((1 : Rat) - (q11EdgeS003G003082F04LogY ^ 2))))) + ((q11EdgeS003G003082F04LogUp - q11EdgeS003G003082F04LogDown) / q11EdgeS003G003082F04LogDown)) + ((q11EdgeS003G003082F04LogK : Rat) * L2.hi))) = q11EdgeS003G003082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G003082F04LogValue : QI := ⟨((530410423495 : Rat) / 137438953472), ((530410423505 : Rat) / 137438953472)⟩
theorem q11EdgeS003G003082F04LogValue_exact : logI q11EdgeS003G003082F04LogArgument = q11EdgeS003G003082F04LogValue := by
  refine q11LogI082_exact q11EdgeS003G003082F04LogArgument q11EdgeS003G003082F04LogK q11EdgeS003G003082F04LogPositive q11EdgeS003G003082F04LogValue q11EdgeS003G003082F04LogK_exact q11EdgeS003G003082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082F04LogArgument = N3.frac (4715778679544535959481891538375770224265961) (99427185411370758423280913475174025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (99427185411370758423280913475174025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99427185411370758423280913475174024999999 rfl
  have hInt7 : (0 : Int) * 99427185411370758423280913475174025000000 < (4715778679544535959481891538375770224265961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4715778679544535959481891538375770224265960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G003082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G003082F04LogPositive.lo = N3.frac (530410423495) (137438953472) := rfl
  have hBridge10 : q11EdgeS003G003082F04LogPositive.hi = N3.frac (530410423505) (137438953472) := rfl
  have hBridge11 : q11EdgeS003G003082F04LogValue.lo = N3.frac (530410423495) (137438953472) := rfl
  have hBridge12 : q11EdgeS003G003082F04LogValue.hi = N3.frac (530410423505) (137438953472) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (530410423495 : Int) * 137438953472 = (530410423495 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS003G003082F04LogPositive.lo = q11EdgeS003G003082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (530410423505 : Int) * 137438953472 = (530410423505 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS003G003082F04LogPositive.hi = q11EdgeS003G003082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G003082F04AtanMagnitude : Rat := ((2170519767536706967469 : Rat) / 67989839512500000000)
def q11EdgeS003G003082F04AtanReduced : Rat := ((67989839512500000000 : Rat) / 2170519767536706967469)
def q11EdgeS003G003082F04AtanRatio : Rat := ((67989839512500000000 : Rat) / 2170519767536706967469)
def q11EdgeS003G003082F04AtanDown : Rat := ((17220672263 : Rat) / 549755813888)
def q11EdgeS003G003082F04AtanUp : Rat := ((34441344527 : Rat) / 1099511627776)
def q11EdgeS003G003082F04AtanIndex : Nat := 0
theorem q11EdgeS003G003082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G003082F04AtanArgument = q11EdgeS003G003082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G003082F04AtanArgument = N3.frac (2170519767536706967469) (67989839512500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (67989839512500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67989839512499999999 rfl
  have hInt5 : (0 : Int) * 67989839512500000000 ≤ (2170519767536706967469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2170519767536706967469 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G003082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G003082F04AtanMagnitude = N3.frac (2170519767536706967469) (67989839512500000000) := rfl
  have hInt8 : (67989839512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (67989839512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2170519767536706967469 : Int) * 67989839512500000000 = (2170519767536706967469 : Int) * 67989839512500000000 := rfl
  have hBridge11 : q11EdgeS003G003082F04AtanArgument = q11EdgeS003G003082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G003082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G003082F04AtanMagnitude = q11EdgeS003G003082F04AtanReduced := by
  have hBridge1 : q11EdgeS003G003082F04AtanMagnitude = N3.frac (2170519767536706967469) (67989839512500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (67989839512500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67989839512499999999 rfl
  have hInt5 : (1 : Int) * 67989839512500000000 < (2170519767536706967469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2102529928024206967468 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G003082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (67989839512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2170519767536706967469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2170519767536706967469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 67989839512500000000 * (2170519767536706967469 : Int) = (67989839512500000000 : Int) * 1 * (2170519767536706967469 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G003082F04AtanMagnitude) = N3.frac (67989839512500000000) (2170519767536706967469) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G003082F04AtanReduced = N3.frac (67989839512500000000) (2170519767536706967469) := rfl
  have hInt14 : (2170519767536706967469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2170519767536706967469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (67989839512500000000 : Int) * 2170519767536706967469 = (67989839512500000000 : Int) * 2170519767536706967469 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G003082F04AtanMagnitude) = q11EdgeS003G003082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G003082F04AtanIndex_exact : atIdx q11EdgeS003G003082F04AtanReduced = q11EdgeS003G003082F04AtanIndex := by
  have hBridge1 : q11EdgeS003G003082F04AtanReduced = N3.frac (67989839512500000000) (2170519767536706967469) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2170519767536706967469 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2170519767536706967468 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (67989839512500000000 : Int) * 8 < (1 : Int) * 2170519767536706967469 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1626601051436706967468 rfl
  have hBridge13 : q11EdgeS003G003082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G003082F04AtanIndex]
theorem q11EdgeS003G003082F04AtanRatio_exact : (q11EdgeS003G003082F04AtanReduced - (q11EdgeS003G003082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G003082F04AtanReduced * ((q11EdgeS003G003082F04AtanIndex : Rat) / 4)) = q11EdgeS003G003082F04AtanRatio := by
  have hBridge1 : q11EdgeS003G003082F04AtanReduced = N3.frac (67989839512500000000) (2170519767536706967469) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G003082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G003082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G003082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G003082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2170519767536706967469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2170519767536706967469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((67989839512500000000 : Int) * 1 - (0 : Int) * 2170519767536706967469) * (2170519767536706967469 : Int) = (67989839512500000000 : Int) * 2170519767536706967469 * 1 := rfl
  have hBridge16 : (q11EdgeS003G003082F04AtanReduced - ((q11EdgeS003G003082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (67989839512500000000) (2170519767536706967469) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2170519767536706967469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (67989839512500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2170519767536706967469 * 1 := rfl
  have hBridge22 : (q11EdgeS003G003082F04AtanReduced * ((q11EdgeS003G003082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G003082F04AtanReduced * ((q11EdgeS003G003082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2170519767536706967469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2170519767536706967469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (67989839512500000000 : Int) * 1 * (2170519767536706967469 : Int) = (67989839512500000000 : Int) * 2170519767536706967469 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G003082F04AtanReduced - ((q11EdgeS003G003082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G003082F04AtanReduced * ((q11EdgeS003G003082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (67989839512500000000) (2170519767536706967469) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G003082F04AtanRatio = N3.frac (67989839512500000000) (2170519767536706967469) := rfl
  have hInt35 : (2170519767536706967469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2170519767536706967469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (67989839512500000000 : Int) * 2170519767536706967469 = (67989839512500000000 : Int) * 2170519767536706967469 := rfl
  have hBridge38 : ((q11EdgeS003G003082F04AtanReduced - ((q11EdgeS003G003082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G003082F04AtanReduced * ((q11EdgeS003G003082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G003082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G003082F04AtanDown_exact : rdn q11EdgeS003G003082F04AtanRatio = q11EdgeS003G003082F04AtanDown := by
  have hBridge1 : q11EdgeS003G003082F04AtanRatio = N3.frac (67989839512500000000) (2170519767536706967469) := rfl
  have hInt2 : 0 < (2170519767536706967469 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (34441344526 : Int) * 2170519767536706967469 ≤ (67989839512500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 392722281095496775306 rfl
  have hInt4 : (67989839512500000000 : Int) * 1099511627776 < ((34441344526 : Int)+1) * 2170519767536706967469 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1777797486441210192162 rfl
  have hBridge5 : (rdn q11EdgeS003G003082F04AtanRatio) = N3.frac (34441344526) 1099511627776 := root129_rdn_cert (34441344526 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G003082F04AtanDown = N3.frac (17220672263) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34441344526 : Int) * 549755813888 = (17220672263 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G003082F04AtanRatio) = q11EdgeS003G003082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G003082F04AtanUp_exact : rup q11EdgeS003G003082F04AtanRatio = q11EdgeS003G003082F04AtanUp := by
  have hBridge1 : q11EdgeS003G003082F04AtanRatio = N3.frac (67989839512500000000) (2170519767536706967469) := rfl
  have hInt2 : 0 < (2170519767536706967469 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((34441344527 : Int)-1) * 2170519767536706967469 < (67989839512500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 392722281095496775305 rfl
  have hInt4 : (67989839512500000000 : Int) * 1099511627776 ≤ (34441344527 : Int) * 2170519767536706967469 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1777797486441210192163 rfl
  have hBridge5 : (rup q11EdgeS003G003082F04AtanRatio) = N3.frac (34441344527) 1099511627776 := root129_rup_cert (34441344527 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G003082F04AtanUp = N3.frac (34441344527) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34441344527 : Int) * 1099511627776 = (34441344527 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G003082F04AtanRatio) = q11EdgeS003G003082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G003082F04AtanH0 : Rat := ((8734932716184723880265618951177478571860131167389299488713045037705928368962949782112999302906282082776810609907423732597 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS003G003082F04AtanH1 : Rat := ((9631303215226057384120741341721415994295883784668015962508191117771501492872554278307759709788027 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS003G003082F04AtanH2 : Rat := ((19118242458201636289619080377708779408158373926279828465162340701038668437 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G003082F04AtanH3 : Rat := ((9036145626415022243574924490738267082626843187935 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G003082F04AtanH4 : Rat := ((3321877039961523312571463 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G003082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G003082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G003082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G003082F04AtanP1 : Rat := ((296551553189657541169 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G003082F04AtanP2 : Rat := ((87942823699198285779626753836270929886561 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G003082F04AtanP3 : Rat := ((26079580959881476209134937368038640313770160949631355357329809 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G003082F04AtanP4 : Rat := ((7733940240188271665320508074544094786811973444764780586619489706199423956328406721 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G003082F04AtanP5 : Rat := ((2293511990503825064238785793931571525736138221975385534528871814068990741445882154649627368772233796849 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G003082F04AtanP6 : Rat := ((680144543043012420000911029197587098046780634960629085903643202319643030614311143368385396411693763198086532806982399976481 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G003082F04AtanH6_exact : hsum (-q11EdgeS003G003082F04AtanDown ^ 2) 6 0 = q11EdgeS003G003082F04AtanH6 := by
  have hBridge1 : q11EdgeS003G003082F04AtanDown = N3.frac (17220672263) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17220672263 : Int) * (17220672263 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (296551553189657541169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G003082F04AtanDown * q11EdgeS003G003082F04AtanDown) = N3.frac (296551553189657541169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F04AtanDown ^ 2) = (q11EdgeS003G003082F04AtanDown * q11EdgeS003G003082F04AtanDown) := pow_two q11EdgeS003G003082F04AtanDown
  have hBridge8 : (q11EdgeS003G003082F04AtanDown ^ 2) = N3.frac (296551553189657541169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082F04AtanDown ^ 2)) = N3.frac (-296551553189657541169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (296551553189657541169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G003082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G003082F04AtanH5_exact : hsum (-q11EdgeS003G003082F04AtanDown ^ 2) 5 1 = q11EdgeS003G003082F04AtanH5 := by
  have hBridge1 : q11EdgeS003G003082F04AtanDown = N3.frac (17220672263) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17220672263 : Int) * (17220672263 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (296551553189657541169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G003082F04AtanDown * q11EdgeS003G003082F04AtanDown) = N3.frac (296551553189657541169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F04AtanDown ^ 2) = (q11EdgeS003G003082F04AtanDown * q11EdgeS003G003082F04AtanDown) := pow_two q11EdgeS003G003082F04AtanDown
  have hBridge8 : (q11EdgeS003G003082F04AtanDown ^ 2) = N3.frac (296551553189657541169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082F04AtanDown ^ 2)) = N3.frac (-296551553189657541169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (296551553189657541169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-296551553189657541169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G003082F04AtanDown ^ 2)) * q11EdgeS003G003082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G003082F04AtanDown ^ 2)) * q11EdgeS003G003082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G003082F04AtanDown ^ 2)) * q11EdgeS003G003082F04AtanH6)) = q11EdgeS003G003082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082F04AtanDown ^ 2) 5 0 q11EdgeS003G003082F04AtanH6 q11EdgeS003G003082F04AtanH5 q11EdgeS003G003082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_accf8f9c4eacc6bb : q11EdgeS003G003082F04AtanH4 = N3.frac (3321877039961523312571463) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G003082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082F04AtanH4_exact : hsum (-q11EdgeS003G003082F04AtanDown ^ 2) 4 2 = q11EdgeS003G003082F04AtanH4 := by
  have hBridge1 : q11EdgeS003G003082F04AtanDown = N3.frac (17220672263) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17220672263 : Int) * (17220672263 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (296551553189657541169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G003082F04AtanDown * q11EdgeS003G003082F04AtanDown) = N3.frac (296551553189657541169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F04AtanDown ^ 2) = (q11EdgeS003G003082F04AtanDown * q11EdgeS003G003082F04AtanDown) := pow_two q11EdgeS003G003082F04AtanDown
  have hBridge8 : (q11EdgeS003G003082F04AtanDown ^ 2) = N3.frac (296551553189657541169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082F04AtanDown ^ 2)) = N3.frac (-296551553189657541169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (296551553189657541169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082F04AtanH4 = N3.frac (3321877039961523312571463) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_accf8f9c4eacc6bb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-296551553189657541169 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-296551553189657541169 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G003082F04AtanDown ^ 2)) * q11EdgeS003G003082F04AtanH5) = N3.frac (-296551553189657541169) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-296551553189657541169 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3321877039961523312571463 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G003082F04AtanDown ^ 2)) * q11EdgeS003G003082F04AtanH5)) = N3.frac (3321877039961523312571463) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3321877039961523312571463 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3321877039961523312571463 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G003082F04AtanDown ^ 2)) * q11EdgeS003G003082F04AtanH5)) = q11EdgeS003G003082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082F04AtanDown ^ 2) 4 1 q11EdgeS003G003082F04AtanH5 q11EdgeS003G003082F04AtanH4 q11EdgeS003G003082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ff8b3176c347fd5b : q11EdgeS003G003082F04AtanH3 = N3.frac (9036145626415022243574924490738267082626843187935) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G003082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082F04AtanH3_exact : hsum (-q11EdgeS003G003082F04AtanDown ^ 2) 3 3 = q11EdgeS003G003082F04AtanH3 := by
  have hBridge1 : q11EdgeS003G003082F04AtanDown = N3.frac (17220672263) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17220672263 : Int) * (17220672263 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (296551553189657541169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G003082F04AtanDown * q11EdgeS003G003082F04AtanDown) = N3.frac (296551553189657541169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F04AtanDown ^ 2) = (q11EdgeS003G003082F04AtanDown * q11EdgeS003G003082F04AtanDown) := pow_two q11EdgeS003G003082F04AtanDown
  have hBridge8 : (q11EdgeS003G003082F04AtanDown ^ 2) = N3.frac (296551553189657541169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082F04AtanDown ^ 2)) = N3.frac (-296551553189657541169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (296551553189657541169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082F04AtanH3 = N3.frac (9036145626415022243574924490738267082626843187935) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ff8b3176c347fd5b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082F04AtanH4 = N3.frac (3321877039961523312571463) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_accf8f9c4eacc6bb
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-296551553189657541169 : Int) * (3321877039961523312571463 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-985107795705651830053630241962014499177060247 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G003082F04AtanDown ^ 2)) * q11EdgeS003G003082F04AtanH4) = N3.frac (-985107795705651830053630241962014499177060247) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-985107795705651830053630241962014499177060247 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9036145626415022243574924490738267082626843187935 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G003082F04AtanDown ^ 2)) * q11EdgeS003G003082F04AtanH4)) = N3.frac (9036145626415022243574924490738267082626843187935) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9036145626415022243574924490738267082626843187935 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9036145626415022243574924490738267082626843187935 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G003082F04AtanDown ^ 2)) * q11EdgeS003G003082F04AtanH4)) = q11EdgeS003G003082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082F04AtanDown ^ 2) 3 2 q11EdgeS003G003082F04AtanH4 q11EdgeS003G003082F04AtanH3 q11EdgeS003G003082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b4a6b50db18d8491 : q11EdgeS003G003082F04AtanH2 = N3.frac (19118242458201636289619080377708779408158373926279828465162340701038668437) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G003082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082F04AtanH2_exact : hsum (-q11EdgeS003G003082F04AtanDown ^ 2) 2 4 = q11EdgeS003G003082F04AtanH2 := by
  have hBridge1 : q11EdgeS003G003082F04AtanDown = N3.frac (17220672263) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17220672263 : Int) * (17220672263 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (296551553189657541169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G003082F04AtanDown * q11EdgeS003G003082F04AtanDown) = N3.frac (296551553189657541169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F04AtanDown ^ 2) = (q11EdgeS003G003082F04AtanDown * q11EdgeS003G003082F04AtanDown) := pow_two q11EdgeS003G003082F04AtanDown
  have hBridge8 : (q11EdgeS003G003082F04AtanDown ^ 2) = N3.frac (296551553189657541169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082F04AtanDown ^ 2)) = N3.frac (-296551553189657541169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (296551553189657541169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082F04AtanH2 = N3.frac (19118242458201636289619080377708779408158373926279828465162340701038668437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b4a6b50db18d8491
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082F04AtanH3 = N3.frac (9036145626415022243574924490738267082626843187935) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ff8b3176c347fd5b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-296551553189657541169 : Int) * (9036145626415022243574924490738267082626843187935 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-2679683020361305830012574504627029207220028915296613149635289466596015 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G003082F04AtanDown ^ 2)) * q11EdgeS003G003082F04AtanH3) = N3.frac (-2679683020361305830012574504627029207220028915296613149635289466596015) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-2679683020361305830012574504627029207220028915296613149635289466596015 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19118242458201636289619080377708779408158373926279828465162340701038668437 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G003082F04AtanDown ^ 2)) * q11EdgeS003G003082F04AtanH3)) = N3.frac (19118242458201636289619080377708779408158373926279828465162340701038668437) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19118242458201636289619080377708779408158373926279828465162340701038668437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19118242458201636289619080377708779408158373926279828465162340701038668437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G003082F04AtanDown ^ 2)) * q11EdgeS003G003082F04AtanH3)) = q11EdgeS003G003082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082F04AtanDown ^ 2) 2 3 q11EdgeS003G003082F04AtanH3 q11EdgeS003G003082F04AtanH2 q11EdgeS003G003082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9d3c0dad5cdb08cf : q11EdgeS003G003082F04AtanH1 = N3.frac (9631303215226057384120741341721415994295883784668015962508191117771501492872554278307759709788027) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G003082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082F04AtanH1_exact : hsum (-q11EdgeS003G003082F04AtanDown ^ 2) 1 5 = q11EdgeS003G003082F04AtanH1 := by
  have hBridge1 : q11EdgeS003G003082F04AtanDown = N3.frac (17220672263) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17220672263 : Int) * (17220672263 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (296551553189657541169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G003082F04AtanDown * q11EdgeS003G003082F04AtanDown) = N3.frac (296551553189657541169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F04AtanDown ^ 2) = (q11EdgeS003G003082F04AtanDown * q11EdgeS003G003082F04AtanDown) := pow_two q11EdgeS003G003082F04AtanDown
  have hBridge8 : (q11EdgeS003G003082F04AtanDown ^ 2) = N3.frac (296551553189657541169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082F04AtanDown ^ 2)) = N3.frac (-296551553189657541169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (296551553189657541169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082F04AtanH1 = N3.frac (9631303215226057384120741341721415994295883784668015962508191117771501492872554278307759709788027) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9d3c0dad5cdb08cf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082F04AtanH2 = N3.frac (19118242458201636289619080377708779408158373926279828465162340701038668437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b4a6b50db18d8491
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-296551553189657541169 : Int) * (19118242458201636289619080377708779408158373926279828465162340701038668437 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-5669544495236151684922996660742960259287009558288526901313011270153910551820078241151268382853 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G003082F04AtanDown ^ 2)) * q11EdgeS003G003082F04AtanH2) = N3.frac (-5669544495236151684922996660742960259287009558288526901313011270153910551820078241151268382853) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-5669544495236151684922996660742960259287009558288526901313011270153910551820078241151268382853 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9631303215226057384120741341721415994295883784668015962508191117771501492872554278307759709788027 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G003082F04AtanDown ^ 2)) * q11EdgeS003G003082F04AtanH2)) = N3.frac (9631303215226057384120741341721415994295883784668015962508191117771501492872554278307759709788027) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9631303215226057384120741341721415994295883784668015962508191117771501492872554278307759709788027 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9631303215226057384120741341721415994295883784668015962508191117771501492872554278307759709788027 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G003082F04AtanDown ^ 2)) * q11EdgeS003G003082F04AtanH2)) = q11EdgeS003G003082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082F04AtanDown ^ 2) 1 4 q11EdgeS003G003082F04AtanH2 q11EdgeS003G003082F04AtanH1 q11EdgeS003G003082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ea178b83c68b3076 : q11EdgeS003G003082F04AtanH0 = N3.frac (8734932716184723880265618951177478571860131167389299488713045037705928368962949782112999302906282082776810609907423732597) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G003082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082F04AtanH0_exact : hsum (-q11EdgeS003G003082F04AtanDown ^ 2) 0 6 = q11EdgeS003G003082F04AtanH0 := by
  have hBridge1 : q11EdgeS003G003082F04AtanDown = N3.frac (17220672263) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17220672263 : Int) * (17220672263 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (296551553189657541169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G003082F04AtanDown * q11EdgeS003G003082F04AtanDown) = N3.frac (296551553189657541169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F04AtanDown ^ 2) = (q11EdgeS003G003082F04AtanDown * q11EdgeS003G003082F04AtanDown) := pow_two q11EdgeS003G003082F04AtanDown
  have hBridge8 : (q11EdgeS003G003082F04AtanDown ^ 2) = N3.frac (296551553189657541169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082F04AtanDown ^ 2)) = N3.frac (-296551553189657541169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (296551553189657541169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082F04AtanH0 = N3.frac (8734932716184723880265618951177478571860131167389299488713045037705928368962949782112999302906282082776810609907423732597) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ea178b83c68b3076
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082F04AtanH1 = N3.frac (9631303215226057384120741341721415994295883784668015962508191117771501492872554278307759709788027) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9d3c0dad5cdb08cf
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-296551553189657541169 : Int) * (9631303215226057384120741341721415994295883784668015962508191117771501492872554278307759709788027 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-2856177927715829849380981430369225554351813229117964371168507619602891084271643074228381776996809728467213223015783563 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G003082F04AtanDown ^ 2)) * q11EdgeS003G003082F04AtanH1) = N3.frac (-2856177927715829849380981430369225554351813229117964371168507619602891084271643074228381776996809728467213223015783563) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-2856177927715829849380981430369225554351813229117964371168507619602891084271643074228381776996809728467213223015783563 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8734932716184723880265618951177478571860131167389299488713045037705928368962949782112999302906282082776810609907423732597 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G003082F04AtanDown ^ 2)) * q11EdgeS003G003082F04AtanH1)) = N3.frac (8734932716184723880265618951177478571860131167389299488713045037705928368962949782112999302906282082776810609907423732597) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8734932716184723880265618951177478571860131167389299488713045037705928368962949782112999302906282082776810609907423732597 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8734932716184723880265618951177478571860131167389299488713045037705928368962949782112999302906282082776810609907423732597 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G003082F04AtanDown ^ 2)) * q11EdgeS003G003082F04AtanH1)) = q11EdgeS003G003082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082F04AtanDown ^ 2) 0 5 q11EdgeS003G003082F04AtanH1 q11EdgeS003G003082F04AtanH0 q11EdgeS003G003082F04AtanH1_exact hBridge33
theorem q11EdgeS003G003082F04AtanP0_exact : (q11EdgeS003G003082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G003082F04AtanP0 := by
  have hBridge1 : q11EdgeS003G003082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G003082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_dc5c74d8ad6b0a06 : q11EdgeS003G003082F04AtanP1 = N3.frac (296551553189657541169) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G003082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082F04AtanP1_exact : (q11EdgeS003G003082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G003082F04AtanP1 := by
  have hBridge1 : q11EdgeS003G003082F04AtanP1 = N3.frac (296551553189657541169) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_dc5c74d8ad6b0a06
  have hBridge2 : q11EdgeS003G003082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G003082F04AtanDown = N3.frac (17220672263) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17220672263 : Int) * (17220672263 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (296551553189657541169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G003082F04AtanDown * q11EdgeS003G003082F04AtanDown) = N3.frac (296551553189657541169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082F04AtanDown ^ 2) = (q11EdgeS003G003082F04AtanDown * q11EdgeS003G003082F04AtanDown) := pow_two q11EdgeS003G003082F04AtanDown
  have hBridge10 : (q11EdgeS003G003082F04AtanDown ^ 2) = N3.frac (296551553189657541169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (296551553189657541169 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (296551553189657541169 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082F04AtanP0 * (q11EdgeS003G003082F04AtanDown ^ 2)) = N3.frac (296551553189657541169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (296551553189657541169 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (296551553189657541169 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082F04AtanP0 * (q11EdgeS003G003082F04AtanDown ^ 2)) = q11EdgeS003G003082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082F04AtanDown ^ 2) 0 q11EdgeS003G003082F04AtanP0 q11EdgeS003G003082F04AtanP1 q11EdgeS003G003082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_04013f3dca70a475 : q11EdgeS003G003082F04AtanP2 = N3.frac (87942823699198285779626753836270929886561) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G003082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082F04AtanP2_exact : (q11EdgeS003G003082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G003082F04AtanP2 := by
  have hBridge1 : q11EdgeS003G003082F04AtanP2 = N3.frac (87942823699198285779626753836270929886561) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_04013f3dca70a475
  have hBridge2 : q11EdgeS003G003082F04AtanP1 = N3.frac (296551553189657541169) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_dc5c74d8ad6b0a06
  have hBridge3 : q11EdgeS003G003082F04AtanDown = N3.frac (17220672263) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17220672263 : Int) * (17220672263 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (296551553189657541169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G003082F04AtanDown * q11EdgeS003G003082F04AtanDown) = N3.frac (296551553189657541169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082F04AtanDown ^ 2) = (q11EdgeS003G003082F04AtanDown * q11EdgeS003G003082F04AtanDown) := pow_two q11EdgeS003G003082F04AtanDown
  have hBridge10 : (q11EdgeS003G003082F04AtanDown ^ 2) = N3.frac (296551553189657541169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (296551553189657541169 : Int) * (296551553189657541169 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (87942823699198285779626753836270929886561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082F04AtanP1 * (q11EdgeS003G003082F04AtanDown ^ 2)) = N3.frac (87942823699198285779626753836270929886561) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (87942823699198285779626753836270929886561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (87942823699198285779626753836270929886561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082F04AtanP1 * (q11EdgeS003G003082F04AtanDown ^ 2)) = q11EdgeS003G003082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082F04AtanDown ^ 2) 1 q11EdgeS003G003082F04AtanP1 q11EdgeS003G003082F04AtanP2 q11EdgeS003G003082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c6381a2678f0fdaa : q11EdgeS003G003082F04AtanP3 = N3.frac (26079580959881476209134937368038640313770160949631355357329809) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G003082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082F04AtanP3_exact : (q11EdgeS003G003082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G003082F04AtanP3 := by
  have hBridge1 : q11EdgeS003G003082F04AtanP3 = N3.frac (26079580959881476209134937368038640313770160949631355357329809) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c6381a2678f0fdaa
  have hBridge2 : q11EdgeS003G003082F04AtanP2 = N3.frac (87942823699198285779626753836270929886561) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_04013f3dca70a475
  have hBridge3 : q11EdgeS003G003082F04AtanDown = N3.frac (17220672263) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17220672263 : Int) * (17220672263 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (296551553189657541169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G003082F04AtanDown * q11EdgeS003G003082F04AtanDown) = N3.frac (296551553189657541169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082F04AtanDown ^ 2) = (q11EdgeS003G003082F04AtanDown * q11EdgeS003G003082F04AtanDown) := pow_two q11EdgeS003G003082F04AtanDown
  have hBridge10 : (q11EdgeS003G003082F04AtanDown ^ 2) = N3.frac (296551553189657541169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (87942823699198285779626753836270929886561 : Int) * (296551553189657541169 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (26079580959881476209134937368038640313770160949631355357329809 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082F04AtanP2 * (q11EdgeS003G003082F04AtanDown ^ 2)) = N3.frac (26079580959881476209134937368038640313770160949631355357329809) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26079580959881476209134937368038640313770160949631355357329809 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (26079580959881476209134937368038640313770160949631355357329809 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082F04AtanP2 * (q11EdgeS003G003082F04AtanDown ^ 2)) = q11EdgeS003G003082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082F04AtanDown ^ 2) 2 q11EdgeS003G003082F04AtanP2 q11EdgeS003G003082F04AtanP3 q11EdgeS003G003082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_07293edf807cb9a0 : q11EdgeS003G003082F04AtanP4 = N3.frac (7733940240188271665320508074544094786811973444764780586619489706199423956328406721) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G003082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082F04AtanP4_exact : (q11EdgeS003G003082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G003082F04AtanP4 := by
  have hBridge1 : q11EdgeS003G003082F04AtanP4 = N3.frac (7733940240188271665320508074544094786811973444764780586619489706199423956328406721) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_07293edf807cb9a0
  have hBridge2 : q11EdgeS003G003082F04AtanP3 = N3.frac (26079580959881476209134937368038640313770160949631355357329809) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c6381a2678f0fdaa
  have hBridge3 : q11EdgeS003G003082F04AtanDown = N3.frac (17220672263) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17220672263 : Int) * (17220672263 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (296551553189657541169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G003082F04AtanDown * q11EdgeS003G003082F04AtanDown) = N3.frac (296551553189657541169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082F04AtanDown ^ 2) = (q11EdgeS003G003082F04AtanDown * q11EdgeS003G003082F04AtanDown) := pow_two q11EdgeS003G003082F04AtanDown
  have hBridge10 : (q11EdgeS003G003082F04AtanDown ^ 2) = N3.frac (296551553189657541169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26079580959881476209134937368038640313770160949631355357329809 : Int) * (296551553189657541169 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (7733940240188271665320508074544094786811973444764780586619489706199423956328406721 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082F04AtanP3 * (q11EdgeS003G003082F04AtanDown ^ 2)) = N3.frac (7733940240188271665320508074544094786811973444764780586619489706199423956328406721) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7733940240188271665320508074544094786811973444764780586619489706199423956328406721 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (7733940240188271665320508074544094786811973444764780586619489706199423956328406721 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082F04AtanP3 * (q11EdgeS003G003082F04AtanDown ^ 2)) = q11EdgeS003G003082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082F04AtanDown ^ 2) 3 q11EdgeS003G003082F04AtanP3 q11EdgeS003G003082F04AtanP4 q11EdgeS003G003082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0ebde1d59fc5eed0 : q11EdgeS003G003082F04AtanP5 = N3.frac (2293511990503825064238785793931571525736138221975385534528871814068990741445882154649627368772233796849) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G003082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082F04AtanP5_exact : (q11EdgeS003G003082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G003082F04AtanP5 := by
  have hBridge1 : q11EdgeS003G003082F04AtanP5 = N3.frac (2293511990503825064238785793931571525736138221975385534528871814068990741445882154649627368772233796849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0ebde1d59fc5eed0
  have hBridge2 : q11EdgeS003G003082F04AtanP4 = N3.frac (7733940240188271665320508074544094786811973444764780586619489706199423956328406721) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_07293edf807cb9a0
  have hBridge3 : q11EdgeS003G003082F04AtanDown = N3.frac (17220672263) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17220672263 : Int) * (17220672263 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (296551553189657541169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G003082F04AtanDown * q11EdgeS003G003082F04AtanDown) = N3.frac (296551553189657541169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082F04AtanDown ^ 2) = (q11EdgeS003G003082F04AtanDown * q11EdgeS003G003082F04AtanDown) := pow_two q11EdgeS003G003082F04AtanDown
  have hBridge10 : (q11EdgeS003G003082F04AtanDown ^ 2) = N3.frac (296551553189657541169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7733940240188271665320508074544094786811973444764780586619489706199423956328406721 : Int) * (296551553189657541169 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (2293511990503825064238785793931571525736138221975385534528871814068990741445882154649627368772233796849 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082F04AtanP4 * (q11EdgeS003G003082F04AtanDown ^ 2)) = N3.frac (2293511990503825064238785793931571525736138221975385534528871814068990741445882154649627368772233796849) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2293511990503825064238785793931571525736138221975385534528871814068990741445882154649627368772233796849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (2293511990503825064238785793931571525736138221975385534528871814068990741445882154649627368772233796849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082F04AtanP4 * (q11EdgeS003G003082F04AtanDown ^ 2)) = q11EdgeS003G003082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082F04AtanDown ^ 2) 4 q11EdgeS003G003082F04AtanP4 q11EdgeS003G003082F04AtanP5 q11EdgeS003G003082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0036f3ed212e7eb5 : q11EdgeS003G003082F04AtanP6 = N3.frac (680144543043012420000911029197587098046780634960629085903643202319643030614311143368385396411693763198086532806982399976481) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G003082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082F04AtanP6_exact : (q11EdgeS003G003082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G003082F04AtanP6 := by
  have hBridge1 : q11EdgeS003G003082F04AtanP6 = N3.frac (680144543043012420000911029197587098046780634960629085903643202319643030614311143368385396411693763198086532806982399976481) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0036f3ed212e7eb5
  have hBridge2 : q11EdgeS003G003082F04AtanP5 = N3.frac (2293511990503825064238785793931571525736138221975385534528871814068990741445882154649627368772233796849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0ebde1d59fc5eed0
  have hBridge3 : q11EdgeS003G003082F04AtanDown = N3.frac (17220672263) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17220672263 : Int) * (17220672263 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (296551553189657541169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G003082F04AtanDown * q11EdgeS003G003082F04AtanDown) = N3.frac (296551553189657541169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082F04AtanDown ^ 2) = (q11EdgeS003G003082F04AtanDown * q11EdgeS003G003082F04AtanDown) := pow_two q11EdgeS003G003082F04AtanDown
  have hBridge10 : (q11EdgeS003G003082F04AtanDown ^ 2) = N3.frac (296551553189657541169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2293511990503825064238785793931571525736138221975385534528871814068990741445882154649627368772233796849 : Int) * (296551553189657541169 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (680144543043012420000911029197587098046780634960629085903643202319643030614311143368385396411693763198086532806982399976481 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082F04AtanP5 * (q11EdgeS003G003082F04AtanDown ^ 2)) = N3.frac (680144543043012420000911029197587098046780634960629085903643202319643030614311143368385396411693763198086532806982399976481) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (680144543043012420000911029197587098046780634960629085903643202319643030614311143368385396411693763198086532806982399976481 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (680144543043012420000911029197587098046780634960629085903643202319643030614311143368385396411693763198086532806982399976481 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082F04AtanP5 * (q11EdgeS003G003082F04AtanDown ^ 2)) = q11EdgeS003G003082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082F04AtanDown ^ 2) 5 q11EdgeS003G003082F04AtanP5 q11EdgeS003G003082F04AtanP6 q11EdgeS003G003082F04AtanP5_exact hBridge19
def q11EdgeS003G003082F04AtanSeries : QI := ⟨((591007074635920855218117608099649035449919653548131220216207065381612064978817853211726520582013570664531783604958468547884132769265433310912868937218316897 : Rat) / (45045 * 2 ^ 507)), ((591007074653086280524991592557424546878819749699383472790741311678014742214286125165015492925513196327959918206414772338496438214458013131936365600766764447 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G003082F04AtanShifted : QI := ⟨((591007074635920855218117608099649035449919653548131220216207065381612064978817853211726520582013570664531783604958468547884132769265433310912868937218316897 : Rat) / (45045 * 2 ^ 507)), ((591007074653086280524991592557424546878819749699383472790741311678014742214286125165015492925513196327959918206414772338496438214458013131936365600766764447 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G003082F04AtanPositive : QI := ⟨((554190642123724933430488743803220471916024289171857500482666398362406448653071059993247988131148197432994583493630164880878390456657391910346154451977927476056302971976221 : Rat) / (859165191650390625 * 2 ^ 507)), ((554190642124052337937195780920505090411414920643170132910148190364385684939969180532834223069451013966488521013449449883706679249926915218072709687059761665838556188837347 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS003G003082F04AtanValue : QI := ⟨((846339369859 : Rat) / 549755813888), ((211584842465 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_07fcbc5f99afc04e : q11EdgeS003G003082F04AtanSeries.lo = N3.frac (591007074635920855218117608099649035449919653548131220216207065381612064978817853211726520582013570664531783604958468547884132769265433310912868937218316897) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G003082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f3b7e77ef33b2382 : q11EdgeS003G003082F04AtanSeries.hi = N3.frac (591007074653086280524991592557424546878819749699383472790741311678014742214286125165015492925513196327959918206414772338496438214458013131936365600766764447) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G003082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082F04AtanSeries_exact : atser q11EdgeS003G003082F04AtanRatio = q11EdgeS003G003082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G003082F04AtanRatio q11EdgeS003G003082F04AtanDown q11EdgeS003G003082F04AtanUp q11EdgeS003G003082F04AtanH0 q11EdgeS003G003082F04AtanP6 q11EdgeS003G003082F04AtanSeries
    q11EdgeS003G003082F04AtanDown_exact q11EdgeS003G003082F04AtanUp_exact q11EdgeS003G003082F04AtanH0_exact q11EdgeS003G003082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082F04AtanDown = N3.frac (17220672263) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G003082F04AtanUp = N3.frac (34441344527) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G003082F04AtanH0 = N3.frac (8734932716184723880265618951177478571860131167389299488713045037705928368962949782112999302906282082776810609907423732597) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ea178b83c68b3076
  have hBridge7 : q11EdgeS003G003082F04AtanP6 = N3.frac (680144543043012420000911029197587098046780634960629085903643202319643030614311143368385396411693763198086532806982399976481) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0036f3ed212e7eb5
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (17220672263 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17220672263 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G003082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (17220672263 : Int) * (8734932716184723880265618951177478571860131167389299488713045037705928368962949782112999302906282082776810609907423732597 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (150421413544773525709203877345069156432708613109802719828280816247092269814065099387495220627296547151328492489636884869721086857011 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G003082F04AtanDown * q11EdgeS003G003082F04AtanH0) = N3.frac (150421413544773525709203877345069156432708613109802719828280816247092269814065099387495220627296547151328492489636884869721086857011) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (17220672263 : Int) * (680144543043012420000911029197587098046780634960629085903643202319643030614311143368385396411693763198086532806982399976481 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (11712546267211613597074194995233671285860856756912033396651912784834373997361127757455770787081114516755378930183041348004158209046503 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G003082F04AtanDown * q11EdgeS003G003082F04AtanP6) = N3.frac (11712546267211613597074194995233671285860856756912033396651912784834373997361127757455770787081114516755378930183041348004158209046503) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11712546267211613597074194995233671285860856756912033396651912784834373997361127757455770787081114516755378930183041348004158209046503 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (11712546267211613597074194995233671285860856756912033396651912784834373997361127757455770787081114516755378930183041348004158209046503 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G003082F04AtanDown * q11EdgeS003G003082F04AtanP6) / (13 : Rat)) = N3.frac (11712546267211613597074194995233671285860856756912033396651912784834373997361127757455770787081114516755378930183041348004158209046503) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((150421413544773525709203877345069156432708613109802719828280816247092269814065099387495220627296547151328492489636884869721086857011 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (11712546267211613597074194995233671285860856756912033396651912784834373997361127757455770787081114516755378930183041348004158209046503 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (591007074635920855218117608099649035449919653548131220216207065381612064978817853211726520582013570664531783604958468547884132769265433310912868937218316897 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G003082F04AtanDown * q11EdgeS003G003082F04AtanH0) - ((q11EdgeS003G003082F04AtanDown * q11EdgeS003G003082F04AtanP6) / (13 : Rat))) = N3.frac (591007074635920855218117608099649035449919653548131220216207065381612064978817853211726520582013570664531783604958468547884132769265433310912868937218316897) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((150421413544773525709203877345069156432708613109802719828280816247092269814065099387495220627296547151328492489636884869721086857011 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (11712546267211613597074194995233671285860856756912033396651912784834373997361127757455770787081114516755378930183041348004158209046503 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (591007074635920855299285553731425517677643824865100562227222802707012456417615608810628732383726186023700275159430592148998908755433909852581685325910582687 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G003082F04AtanDown * q11EdgeS003G003082F04AtanH0) + ((q11EdgeS003G003082F04AtanDown * q11EdgeS003G003082F04AtanP6) / (13 : Rat))) = N3.frac (591007074635920855299285553731425517677643824865100562227222802707012456417615608810628732383726186023700275159430592148998908755433909852581685325910582687) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((34441344527 : Int) * 549755813888 - (17220672263 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G003082F04AtanUp - q11EdgeS003G003082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((591007074635920855299285553731425517677643824865100562227222802707012456417615608810628732383726186023700275159430592148998908755433909852581685325910582687 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (591007074653086280524991592557424546878819749699383472790741311678014742214286125165015492925513196327959918206414772338496438214458013131936365600766764447 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G003082F04AtanDown * q11EdgeS003G003082F04AtanH0) + ((q11EdgeS003G003082F04AtanDown * q11EdgeS003G003082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G003082F04AtanUp - q11EdgeS003G003082F04AtanDown)) = N3.frac (591007074653086280524991592557424546878819749699383472790741311678014742214286125165015492925513196327959918206414772338496438214458013131936365600766764447) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G003082F04AtanSeries.lo = N3.frac (591007074635920855218117608099649035449919653548131220216207065381612064978817853211726520582013570664531783604958468547884132769265433310912868937218316897) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_07fcbc5f99afc04e
  have hBridge52 : q11EdgeS003G003082F04AtanSeries.hi = N3.frac (591007074653086280524991592557424546878819749699383472790741311678014742214286125165015492925513196327959918206414772338496438214458013131936365600766764447) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f3b7e77ef33b2382
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (591007074635920855218117608099649035449919653548131220216207065381612064978817853211726520582013570664531783604958468547884132769265433310912868937218316897 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (591007074635920855218117608099649035449919653548131220216207065381612064978817853211726520582013570664531783604958468547884132769265433310912868937218316897 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G003082F04AtanDown * q11EdgeS003G003082F04AtanH0) - ((q11EdgeS003G003082F04AtanDown * q11EdgeS003G003082F04AtanP6) / (13 : Rat))) = q11EdgeS003G003082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (591007074653086280524991592557424546878819749699383472790741311678014742214286125165015492925513196327959918206414772338496438214458013131936365600766764447 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (591007074653086280524991592557424546878819749699383472790741311678014742214286125165015492925513196327959918206414772338496438214458013131936365600766764447 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G003082F04AtanDown * q11EdgeS003G003082F04AtanH0) + ((q11EdgeS003G003082F04AtanDown * q11EdgeS003G003082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G003082F04AtanUp - q11EdgeS003G003082F04AtanDown)) = q11EdgeS003G003082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_73b1227a11bcae58 : q11EdgeS003G003082F04AtanShifted.lo = N3.frac (591007074635920855218117608099649035449919653548131220216207065381612064978817853211726520582013570664531783604958468547884132769265433310912868937218316897) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G003082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_19f601c7a800e6f1 : q11EdgeS003G003082F04AtanShifted.hi = N3.frac (591007074653086280524991592557424546878819749699383472790741311678014742214286125165015492925513196327959918206414772338496438214458013131936365600766764447) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G003082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082F04AtanShifted_exact : atanS q11EdgeS003G003082F04AtanReduced = q11EdgeS003G003082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G003082F04AtanReduced q11EdgeS003G003082F04AtanRatio q11EdgeS003G003082F04AtanIndex q11EdgeS003G003082F04AtanSeries q11EdgeS003G003082F04AtanShifted
    q11EdgeS003G003082F04AtanIndex_exact q11EdgeS003G003082F04AtanRatio_exact q11EdgeS003G003082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082F04AtanSeries.lo = N3.frac (591007074635920855218117608099649035449919653548131220216207065381612064978817853211726520582013570664531783604958468547884132769265433310912868937218316897) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_07fcbc5f99afc04e
  have hBridge5 : q11EdgeS003G003082F04AtanSeries.hi = N3.frac (591007074653086280524991592557424546878819749699383472790741311678014742214286125165015492925513196327959918206414772338496438214458013131936365600766764447) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f3b7e77ef33b2382
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (591007074635920855218117608099649035449919653548131220216207065381612064978817853211726520582013570664531783604958468547884132769265433310912868937218316897 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (591007074635920855218117608099649035449919653548131220216207065381612064978817853211726520582013570664531783604958468547884132769265433310912868937218316897 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G003082F04AtanSeries.lo) = N3.frac (591007074635920855218117608099649035449919653548131220216207065381612064978817853211726520582013570664531783604958468547884132769265433310912868937218316897) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (591007074653086280524991592557424546878819749699383472790741311678014742214286125165015492925513196327959918206414772338496438214458013131936365600766764447 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (591007074653086280524991592557424546878819749699383472790741311678014742214286125165015492925513196327959918206414772338496438214458013131936365600766764447 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G003082F04AtanSeries.hi) = N3.frac (591007074653086280524991592557424546878819749699383472790741311678014742214286125165015492925513196327959918206414772338496438214458013131936365600766764447) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G003082F04AtanShifted.lo = N3.frac (591007074635920855218117608099649035449919653548131220216207065381612064978817853211726520582013570664531783604958468547884132769265433310912868937218316897) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_73b1227a11bcae58
  have hBridge17 : q11EdgeS003G003082F04AtanShifted.hi = N3.frac (591007074653086280524991592557424546878819749699383472790741311678014742214286125165015492925513196327959918206414772338496438214458013131936365600766764447) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_19f601c7a800e6f1
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (591007074635920855218117608099649035449919653548131220216207065381612064978817853211726520582013570664531783604958468547884132769265433310912868937218316897 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (591007074635920855218117608099649035449919653548131220216207065381612064978817853211726520582013570664531783604958468547884132769265433310912868937218316897 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G003082F04AtanSeries.lo) = q11EdgeS003G003082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (591007074653086280524991592557424546878819749699383472790741311678014742214286125165015492925513196327959918206414772338496438214458013131936365600766764447 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (591007074653086280524991592557424546878819749699383472790741311678014742214286125165015492925513196327959918206414772338496438214458013131936365600766764447 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G003082F04AtanSeries.hi) = q11EdgeS003G003082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G003082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_0f65077099fbe31b : q11EdgeS003G003082F04AtanPositive.lo = N3.frac (554190642123724933430488743803220471916024289171857500482666398362406448653071059993247988131148197432994583493630164880878390456657391910346154451977927476056302971976221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G003082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_39901eeb31234480 : q11EdgeS003G003082F04AtanPositive.hi = N3.frac (554190642124052337937195780920505090411414920643170132910148190364385684939969180532834223069451013966488521013449449883706679249926915218072709687059761665838556188837347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G003082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082F04AtanPositive_exact : atanP q11EdgeS003G003082F04AtanMagnitude = q11EdgeS003G003082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G003082F04AtanMagnitude q11EdgeS003G003082F04AtanReduced q11EdgeS003G003082F04AtanShifted q11EdgeS003G003082F04AtanPositive
    q11EdgeS003G003082F04AtanReduced_exact q11EdgeS003G003082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082F04AtanMagnitude = N3.frac (2170519767536706967469) (67989839512500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (67989839512500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67989839512499999999 rfl
  have hInt7 : (1 : Int) * 67989839512500000000 < (2170519767536706967469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2102529928024206967468 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G003082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G003082F04AtanShifted.lo = N3.frac (591007074635920855218117608099649035449919653548131220216207065381612064978817853211726520582013570664531783604958468547884132769265433310912868937218316897) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_73b1227a11bcae58
  have hBridge24 : q11EdgeS003G003082F04AtanShifted.hi = N3.frac (591007074653086280524991592557424546878819749699383472790741311678014742214286125165015492925513196327959918206414772338496438214458013131936365600766764447) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_19f601c7a800e6f1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (591007074653086280524991592557424546878819749699383472790741311678014742214286125165015492925513196327959918206414772338496438214458013131936365600766764447 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (554190642123724933430488743803220471916024289171857500482666398362406448653071059993247988131148197432994583493630164880878390456657391910346154451977927476056302971976221 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G003082F04AtanShifted.hi) = N3.frac (554190642123724933430488743803220471916024289171857500482666398362406448653071059993247988131148197432994583493630164880878390456657391910346154451977927476056302971976221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (591007074635920855218117608099649035449919653548131220216207065381612064978817853211726520582013570664531783604958468547884132769265433310912868937218316897 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (554190642124052337937195780920505090411414920643170132910148190364385684939969180532834223069451013966488521013449449883706679249926915218072709687059761665838556188837347 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G003082F04AtanShifted.lo) = N3.frac (554190642124052337937195780920505090411414920643170132910148190364385684939969180532834223069451013966488521013449449883706679249926915218072709687059761665838556188837347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G003082F04AtanPositive.lo = N3.frac (554190642123724933430488743803220471916024289171857500482666398362406448653071059993247988131148197432994583493630164880878390456657391910346154451977927476056302971976221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0f65077099fbe31b
  have hBridge46 : q11EdgeS003G003082F04AtanPositive.hi = N3.frac (554190642124052337937195780920505090411414920643170132910148190364385684939969180532834223069451013966488521013449449883706679249926915218072709687059761665838556188837347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_39901eeb31234480
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (554190642123724933430488743803220471916024289171857500482666398362406448653071059993247988131148197432994583493630164880878390456657391910346154451977927476056302971976221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (554190642123724933430488743803220471916024289171857500482666398362406448653071059993247988131148197432994583493630164880878390456657391910346154451977927476056302971976221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G003082F04AtanShifted.hi) = q11EdgeS003G003082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (554190642124052337937195780920505090411414920643170132910148190364385684939969180532834223069451013966488521013449449883706679249926915218072709687059761665838556188837347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (554190642124052337937195780920505090411414920643170132910148190364385684939969180532834223069451013966488521013449449883706679249926915218072709687059761665838556188837347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G003082F04AtanShifted.lo) = q11EdgeS003G003082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G003082F04AtanValue_exact : atanI q11EdgeS003G003082F04AtanArgument = q11EdgeS003G003082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G003082F04AtanArgument q11EdgeS003G003082F04AtanMagnitude q11EdgeS003G003082F04AtanPositive q11EdgeS003G003082F04AtanValue
    q11EdgeS003G003082F04AtanMagnitude_exact q11EdgeS003G003082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082F04AtanArgument = N3.frac (2170519767536706967469) (67989839512500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (67989839512500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67989839512499999999 rfl
  have hInt7 : (0 : Int) * 67989839512500000000 ≤ (2170519767536706967469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2170519767536706967469 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G003082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G003082F04AtanPositive.lo = N3.frac (554190642123724933430488743803220471916024289171857500482666398362406448653071059993247988131148197432994583493630164880878390456657391910346154451977927476056302971976221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0f65077099fbe31b
  have hBridge10 : q11EdgeS003G003082F04AtanPositive.hi = N3.frac (554190642124052337937195780920505090411414920643170132910148190364385684939969180532834223069451013966488521013449449883706679249926915218072709687059761665838556188837347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_39901eeb31234480
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1692678739718 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (554190642123724933430488743803220471916024289171857500482666398362406448653071059993247988131148197432994583493630164880878390456657391910346154451977927476056302971976221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 98278689606629286422055399325888921459775368131907406684414110029678810126093233329018896536312694256154268267435712647748083164347153798056543553547345742201263275114496 rfl
  have hInt13 : (554190642123724933430488743803220471916024289171857500482666398362406448653071059993247988131148197432994583493630164880878390456657391910346154451977927476056302971976221 : Int) * 1099511627776 < ((1692678739718 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 261706368822769420938159761547156009720885376409132274571139746600912857010255803108278225799674495096535406260215516352765079240705110679695369349927854257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS003G003082F04AtanPositive.lo) = N3.frac (1692678739718) 1099511627776 := root129_rdn_cert (1692678739718 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1692678739720 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (554190642124052337937195780920505090411414920643170132910148190364385684939969180532834223069451013966488521013449449883706679249926915218072709687059761665838556188837347 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 98278693287883269441501745406953152282600951322935126126508156959765799345264819428214511747730371947606908555981058555627245929291393746306481225287487210190240871350271 rfl
  have hInt17 : (554190642124052337937195780920505090411414920643170132910148190364385684939969180532834223069451013966488521013449449883706679249926915218072709687059761665838556188837347 : Int) * 1099511627776 ≤ (1692678739720 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 261706365141515437918713415466091778898059793218104555129045699670825867791084217009082610588256817405082765971670170444885916475760870731445431678187712789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS003G003082F04AtanPositive.hi) = N3.frac (1692678739720) 1099511627776 := root129_rup_cert (1692678739720 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G003082F04AtanValue.lo = N3.frac (846339369859) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G003082F04AtanValue.hi = N3.frac (211584842465) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1692678739718 : Int) * 549755813888 = (846339369859 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G003082F04AtanPositive.lo) = q11EdgeS003G003082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1692678739720 : Int) * 137438953472 = (211584842465 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G003082F04AtanPositive.hi) = q11EdgeS003G003082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G003082F04 : EV := ⟨⟨((7400839785625 : Rat) / 1099511627776), ((3700419892951 : Rat) / 549755813888)⟩, ⟨((530410423495 : Rat) / 274877906944), ((530410423505 : Rat) / 274877906944)⟩, ⟨((846339369859 : Rat) / 549755813888), ((211584842465 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS003G003082F04AtU_exact : edge q11EdgeS003G003082F04U q11EdgeS003G003082Y = q11EdgeS003G003082F04 := by
  refine q11Edge082_exact q11EdgeS003G003082F04U q11EdgeS003G003082Y q11EdgeS003G003082F04LogArgument q11EdgeS003G003082F04AtanArgument q11EdgeS003G003082F04LogValue q11EdgeS003G003082F04AtanValue q11EdgeS003G003082F04
    q11EdgeS003G003082F04LogArgument_exact q11EdgeS003G003082F04AtanArgument_exact q11EdgeS003G003082F04LogValue_exact q11EdgeS003G003082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082F04U = N3.frac (2170519767536706967469) (315320765905721405000) := rfl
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
  have hInt18 : (0 : Int) * 315320765905721405000 ≤ (2170519767536706967469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2170519767536706967469 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G003082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (63064153181144281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63064153181144280 rfl
  have hInt22 : (0 : Int) * 63064153181144281 ≤ (13597967902500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13597967902500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G003082F04LogValue.lo = N3.frac (530410423495) (137438953472) := rfl
  have hBridge25 : q11EdgeS003G003082F04LogValue.hi = N3.frac (530410423505) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (530410423495 : Int) * (274877906944 : Int) = (530410423495 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082F04LogValue.lo) = N3.frac (530410423495) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (530410423505 : Int) * (274877906944 : Int) = (530410423505 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082F04LogValue.hi) = N3.frac (530410423505) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G003082F04AtanValue.lo = N3.frac (846339369859) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G003082F04AtanValue.hi = N3.frac (211584842465) (137438953472) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((530410423495 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (255532516551 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082F04LogValue.lo) - (1 : Rat)) = N3.frac (255532516551) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (86674712148143696240778936320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2170519767536706967469 : Int) * (255532516551 : Int) * (86674712148143696240778936320000 : Int) = (554638378422346245664809261079419 : Int) * 315320765905721405000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS003G003082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082F04LogValue.lo) - (1 : Rat))) = N3.frac (554638378422346245664809261079419) (86674712148143696240778936320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (63064153181144281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1083433901851796203009736704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (13597967902500000 : Int) * (846339369859 : Int) * (1083433901851796203009736704 : Int) = (359640487061398685960859375 : Int) * 63064153181144281 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G003082Y * q11EdgeS003G003082F04AtanValue.lo) = N3.frac (359640487061398685960859375) (1083433901851796203009736704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (86674712148143696240778936320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1083433901851796203009736704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (86674712148143696240778936320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((554638378422346245664809261079419 : Int) * 1083433901851796203009736704 + (359640487061398685960859375 : Int) * 86674712148143696240778936320000) * (86674712148143696240778936320000 : Int) = (583409617387258140541678011079419 : Int) * 86674712148143696240778936320000 * 1083433901851796203009736704 := rfl
  have hBridge57 : ((q11EdgeS003G003082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082F04AtanValue.lo)) = N3.frac (583409617387258140541678011079419) (86674712148143696240778936320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((530410423505 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (255532516561 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082F04LogValue.hi) - (1 : Rat)) = N3.frac (255532516561) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (86674712148143696240778936320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2170519767536706967469 : Int) * (255532516561 : Int) * (86674712148143696240778936320000 : Int) = (554638378444051443340176330754109 : Int) * 315320765905721405000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS003G003082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082F04LogValue.hi) - (1 : Rat))) = N3.frac (554638378444051443340176330754109) (86674712148143696240778936320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (63064153181144281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (270858475462949050752434176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (13597967902500000 : Int) * (211584842465 : Int) * (270858475462949050752434176 : Int) = (89910121765455905614453125 : Int) * 63064153181144281 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS003G003082Y * q11EdgeS003G003082F04AtanValue.hi) = N3.frac (89910121765455905614453125) (270858475462949050752434176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (86674712148143696240778936320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (270858475462949050752434176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (86674712148143696240778936320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((554638378444051443340176330754109 : Int) * 270858475462949050752434176 + (89910121765455905614453125 : Int) * 86674712148143696240778936320000) * (86674712148143696240778936320000 : Int) = (583409617408997333136801330754109 : Int) * 86674712148143696240778936320000 * 270858475462949050752434176 := rfl
  have hBridge77 : ((q11EdgeS003G003082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082F04AtanValue.hi)) = N3.frac (583409617408997333136801330754109) (86674712148143696240778936320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (86674712148143696240778936320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7400839785625 : Int) * 86674712148143696240778936320000 ≤ (583409617387258140541678011079419 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61174140185866874873821102342144 rfl
  have hInt80 : (583409617387258140541678011079419 : Int) * 1099511627776 < ((7400839785625 : Int)+1) * 86674712148143696240778936320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25500571962276821366957833977855 rfl
  have hBridge81 : (rdn ((q11EdgeS003G003082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082F04AtanValue.lo))) = N3.frac (7400839785625) 1099511627776 := root129_rdn_cert (7400839785625 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (86674712148143696240778936320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7400839785902 : Int)-1) * 86674712148143696240778936320000 < (583409617408997333136801330754109 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41448624098213647394043366211583 rfl
  have hInt84 : (583409617408997333136801330754109 : Int) * 1099511627776 ≤ (7400839785902 : Int) * 86674712148143696240778936320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45226088049930048846735570108416 rfl
  have hBridge85 : (rup ((q11EdgeS003G003082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082F04AtanValue.hi))) = N3.frac (7400839785902) 1099511627776 := root129_rup_cert (7400839785902 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G003082F04.g.lo = N3.frac (7400839785625) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7400839785625 : Int) * 1099511627776 = (7400839785625 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G003082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082F04AtanValue.lo))) = q11EdgeS003G003082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G003082F04.g.hi = N3.frac (3700419892951) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7400839785902 : Int) * 549755813888 = (3700419892951 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G003082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082F04AtanValue.hi))) = q11EdgeS003G003082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G003082F04.l.lo = N3.frac (530410423495) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (530410423495 : Int) * 274877906944 = (530410423495 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082F04LogValue.lo) = q11EdgeS003G003082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G003082F04.l.hi = N3.frac (530410423505) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (530410423505 : Int) * 274877906944 = (530410423505 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082F04LogValue.hi) = q11EdgeS003G003082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G003082F04.a.lo = N3.frac (846339369859) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (846339369859 : Int) * 549755813888 = (846339369859 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G003082F04AtanValue.lo = q11EdgeS003G003082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G003082F04.a.hi = N3.frac (211584842465) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (211584842465 : Int) * 137438953472 = (211584842465 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS003G003082F04AtanValue.hi = q11EdgeS003G003082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G003082F04_exact : edge (q11EdgeS003G003082X + frequencyEdge 4) q11EdgeS003G003082Y = q11EdgeS003G003082F04 := by
  rw [q11EdgeS003G003082F04U_exact]
  exact q11EdgeS003G003082F04AtU_exact

end Li2Lean.P0.Q11Data
end
