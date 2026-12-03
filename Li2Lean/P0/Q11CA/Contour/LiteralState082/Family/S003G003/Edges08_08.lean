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
def q11EdgeS003G003082P08U : Rat := ((357425363578808888719 : Rat) / 315320765905721405000)
def q11EdgeS003G003082P08LogArgument : Rat := ((132375508806379229888706339654123725460961 : Rat) / 99427185411370758423280913475174025000000)
def q11EdgeS003G003082P08AtanArgument : Rat := ((357425363578808888719 : Rat) / 67989839512500000000)
theorem q11EdgeS003G003082P08U_exact : q11EdgeS003G003082X - pinnedEdge 8 = q11EdgeS003G003082P08U := by
  have hBridge1 : q11EdgeS003G003082X = N3.frac (751576320960960644969) (315320765905721405000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751576320960960644969 : Int) * 32 - (40 : Int) * 315320765905721405000) * (315320765905721405000 : Int) = (357425363578808888719 : Int) * 315320765905721405000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G003082X - pinnedEdge 8) = N3.frac (357425363578808888719) (315320765905721405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G003082P08U = N3.frac (357425363578808888719) (315320765905721405000) := rfl
  have hInt9 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (357425363578808888719 : Int) * 315320765905721405000 = (357425363578808888719 : Int) * 315320765905721405000 := rfl
  have hBridge12 : (q11EdgeS003G003082X - pinnedEdge 8) = q11EdgeS003G003082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G003082P08LogArgument_exact : q11EdgeS003G003082P08U ^ 2 + q11EdgeS003G003082Y ^ 2 = q11EdgeS003G003082P08LogArgument := by
  have hBridge1 : q11EdgeS003G003082P08U = N3.frac (357425363578808888719) (315320765905721405000) := rfl
  have hInt2 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (357425363578808888719 : Int) * (357425363578808888719 : Int) * (99427185411370758423280913475174025000000 : Int) = (127752890529443723651050089654123725460961 : Int) * 315320765905721405000 * 315320765905721405000 := rfl
  have hBridge6 : (q11EdgeS003G003082P08U * q11EdgeS003G003082P08U) = N3.frac (127752890529443723651050089654123725460961) (99427185411370758423280913475174025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P08U ^ 2) = (q11EdgeS003G003082P08U * q11EdgeS003G003082P08U) := pow_two q11EdgeS003G003082P08U
  have hBridge8 : (q11EdgeS003G003082P08U ^ 2) = N3.frac (127752890529443723651050089654123725460961) (99427185411370758423280913475174025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((127752890529443723651050089654123725460961 : Int) * 3977087416454830336931236539006961 + (184904731077420249506250000000000 : Int) * 99427185411370758423280913475174025000000) * (99427185411370758423280913475174025000000 : Int) = (132375508806379229888706339654123725460961 : Int) * 99427185411370758423280913475174025000000 * 3977087416454830336931236539006961 := rfl
  have hBridge21 : ((q11EdgeS003G003082P08U ^ 2) + (q11EdgeS003G003082Y ^ 2)) = N3.frac (132375508806379229888706339654123725460961) (99427185411370758423280913475174025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G003082P08LogArgument = N3.frac (132375508806379229888706339654123725460961) (99427185411370758423280913475174025000000) := rfl
  have hInt23 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (132375508806379229888706339654123725460961 : Int) * 99427185411370758423280913475174025000000 = (132375508806379229888706339654123725460961 : Int) * 99427185411370758423280913475174025000000 := rfl
  have hBridge26 : ((q11EdgeS003G003082P08U ^ 2) + (q11EdgeS003G003082Y ^ 2)) = q11EdgeS003G003082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G003082P08AtanArgument_exact : q11EdgeS003G003082P08U / q11EdgeS003G003082Y = q11EdgeS003G003082P08AtanArgument := by
  have hBridge1 : q11EdgeS003G003082P08U = N3.frac (357425363578808888719) (315320765905721405000) := rfl
  have hBridge2 : q11EdgeS003G003082Y = N3.frac (13597967902500000) (63064153181144281) := rfl
  have hInt3 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (63064153181144281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (67989839512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13597967902500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (357425363578808888719 : Int) * 63064153181144281 * (67989839512500000000 : Int) = (357425363578808888719 : Int) * 315320765905721405000 * (13597967902500000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G003082P08U / q11EdgeS003G003082Y) = N3.frac (357425363578808888719) (67989839512500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G003082P08AtanArgument = N3.frac (357425363578808888719) (67989839512500000000) := rfl
  have hInt10 : (67989839512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (67989839512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (357425363578808888719 : Int) * 67989839512500000000 = (357425363578808888719 : Int) * 67989839512500000000 := rfl
  have hBridge13 : (q11EdgeS003G003082P08U / q11EdgeS003G003082Y) = q11EdgeS003G003082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G003082P08LogK : Int := 0
def q11EdgeS003G003082P08LogDown : Rat := ((1463869368957 : Rat) / 1099511627776)
def q11EdgeS003G003082P08LogUp : Rat := ((731934684479 : Rat) / 549755813888)
def q11EdgeS003G003082P08LogY : Rat := ((364357741181 : Rat) / 2563380996733)
theorem q11EdgeS003G003082P08LogK_exact : logRed q11EdgeS003G003082P08LogArgument = q11EdgeS003G003082P08LogK := by
  have hBridge1 : q11EdgeS003G003082P08LogArgument = N3.frac (132375508806379229888706339654123725460961) (99427185411370758423280913475174025000000) := rfl
  have hInt2 : (99427185411370758423280913475174025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (41638836018167079413622167051199615884641 : Int) * 132375508806379229888706339654123725460961 + (-55437173256036816096800719736972489157261 : Int) * 99427185411370758423280913475174025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G003082P08LogArgument.num = (132375508806379229888706339654123725460961 : Int) ∧ q11EdgeS003G003082P08LogArgument.den = (99427185411370758423280913475174025000000 : Nat) := N3.canonical hInt2 (41638836018167079413622167051199615884641) (-55437173256036816096800719736972489157261) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 132375508806379229888706339654123725460961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (132375508806379229888706339654123725460961 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 132375508806379229888706339654123725460961 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 99427185411370758423280913475174025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (99427185411370758423280913475174025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 99427185411370758423280913475174025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (132375508806379229888706339654123725460961 : Int) * 1 * (99427185411370758423280913475174025000000 : Int) = (132375508806379229888706339654123725460961 : Int) * 99427185411370758423280913475174025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS003G003082P08LogArgument / pow2z (0 : Int)) = N3.frac (132375508806379229888706339654123725460961) (99427185411370758423280913475174025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (99427185411370758423280913475174025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99427185411370758423280913475174024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (132375508806379229888706339654123725460961 : Int) * 3 ≤ (4 : Int) * 99427185411370758423280913475174025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 582215226345344027004634938324923617117 rfl
  have hBridge42 : (q11EdgeS003G003082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (99427185411370758423280913475174025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99427185411370758423280913475174024999999 rfl
  have hInt45 : (2 : Int) * 99427185411370758423280913475174025000000 ≤ (132375508806379229888706339654123725460961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 198272155596396172819557192012023126382883 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G003082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 136 = 0 := rfl
  have he : (Nat.log2 q11EdgeS003G003082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G003082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 132375508806379229888706339654123725460961 : Int) - (Nat.log2 99427185411370758423280913475174025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G003082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS003G003082P08LogDown_exact : rdn (q11EdgeS003G003082P08LogArgument / pow2z q11EdgeS003G003082P08LogK) = q11EdgeS003G003082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G003082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G003082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G003082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P08LogArgument = N3.frac (132375508806379229888706339654123725460961) (99427185411370758423280913475174025000000) := rfl
  have hInt10 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (132375508806379229888706339654123725460961 : Int) * 1 * (99427185411370758423280913475174025000000 : Int) = (132375508806379229888706339654123725460961 : Int) * 99427185411370758423280913475174025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082P08LogArgument / pow2z q11EdgeS003G003082P08LogK) = N3.frac (132375508806379229888706339654123725460961) (99427185411370758423280913475174025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (99427185411370758423280913475174025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1463869368957 : Int) * 99427185411370758423280913475174025000000 ≤ (132375508806379229888706339654123725460961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 64301282238095725510796349974823126252736 rfl
  have hInt18 : (132375508806379229888706339654123725460961 : Int) * 1099511627776 < ((1463869368957 : Int)+1) * 99427185411370758423280913475174025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35125903173275032912484563500350898747263 rfl
  have hBridge19 : (rdn (q11EdgeS003G003082P08LogArgument / pow2z q11EdgeS003G003082P08LogK)) = N3.frac (1463869368957) 1099511627776 := root129_rdn_cert (1463869368957 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G003082P08LogDown = N3.frac (1463869368957) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1463869368957 : Int) * 1099511627776 = (1463869368957 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G003082P08LogArgument / pow2z q11EdgeS003G003082P08LogK)) = q11EdgeS003G003082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G003082P08LogUp_exact : rup (q11EdgeS003G003082P08LogArgument / pow2z q11EdgeS003G003082P08LogK) = q11EdgeS003G003082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G003082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G003082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G003082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P08LogArgument = N3.frac (132375508806379229888706339654123725460961) (99427185411370758423280913475174025000000) := rfl
  have hInt10 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (132375508806379229888706339654123725460961 : Int) * 1 * (99427185411370758423280913475174025000000 : Int) = (132375508806379229888706339654123725460961 : Int) * 99427185411370758423280913475174025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082P08LogArgument / pow2z q11EdgeS003G003082P08LogK) = N3.frac (132375508806379229888706339654123725460961) (99427185411370758423280913475174025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (99427185411370758423280913475174025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1463869368958 : Int)-1) * 99427185411370758423280913475174025000000 < (132375508806379229888706339654123725460961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64301282238095725510796349974823126252735 rfl
  have hInt18 : (132375508806379229888706339654123725460961 : Int) * 1099511627776 ≤ (1463869368958 : Int) * 99427185411370758423280913475174025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35125903173275032912484563500350898747264 rfl
  have hBridge19 : (rup (q11EdgeS003G003082P08LogArgument / pow2z q11EdgeS003G003082P08LogK)) = N3.frac (1463869368958) 1099511627776 := root129_rup_cert (1463869368958 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G003082P08LogUp = N3.frac (731934684479) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1463869368958 : Int) * 549755813888 = (731934684479 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G003082P08LogArgument / pow2z q11EdgeS003G003082P08LogK)) = q11EdgeS003G003082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G003082P08LogY_exact : logCoordinate q11EdgeS003G003082P08LogDown = q11EdgeS003G003082P08LogY := by
  have hBridge1 : q11EdgeS003G003082P08LogDown = N3.frac (1463869368957) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1463869368957 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (364357741181 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G003082P08LogDown - (1 : Rat)) = N3.frac (364357741181) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1463869368957 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2563380996733 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G003082P08LogDown + (1 : Rat)) = N3.frac (2563380996733) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2563380996733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2563380996733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (364357741181 : Int) * 1099511627776 * (2563380996733 : Int) = (364357741181 : Int) * 1099511627776 * (2563380996733 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G003082P08LogDown - (1 : Rat)) / (q11EdgeS003G003082P08LogDown + (1 : Rat))) = N3.frac (364357741181) (2563380996733) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G003082P08LogDown = ((q11EdgeS003G003082P08LogDown - (1 : Rat)) / (q11EdgeS003G003082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G003082P08LogDown = N3.frac (364357741181) (2563380996733) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G003082P08LogY = N3.frac (364357741181) (2563380996733) := rfl
  have hInt23 : (2563380996733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2563380996733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (364357741181 : Int) * 2563380996733 = (364357741181 : Int) * 2563380996733 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G003082P08LogDown = q11EdgeS003G003082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G003082P08LogH0 : Rat := ((6105025858109661252358561841517361096081557255181351212753301020821693171725162654041664567388147401687018083331320594974950996 : Rat) / 6063687385036928643451672157952021544841696799183177819753725418075517140112809382989669990102224273337270566966311027568397255)
def q11EdgeS003G003082P08LogH1 : Rat := ((311385531266106824118536211743968304213891888117988288946836185757762114390608477203878534887896302181 : Rat) / 922806154296281272078826061680292529737286194580255578231591450828715730702352476745053455246645193295)
def q11EdgeS003G003082P08LogH2 : Rat := ((28499380615145754223743355882045646880071215695705472695460012621725514269856 : Rat) / 140437846533525721874694484055530203592712177973417349601989888846741398101655)
def q11EdgeS003G003082P08LogH3 : Rat := ((4342804727411540165618477448666533032293168491960735 : Rat) / 29921673263677151686091160807624178059088297451722053)
def q11EdgeS003G003082P08LogH4 : Rat := ((73474952550557239372879028 : Rat) / 650521291306774987110655611)
def q11EdgeS003G003082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G003082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G003082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G003082P08LogP1 : Rat := ((132756563558520583274761 : Rat) / 6570922134411868556673289)
def q11EdgeS003G003082P08LogP2 : Rat := ((17624305167867515312570351954465236886819607121 : Rat) / 43177017696503826386855931901333590272854686077521)
def q11EdgeS003G003082P08LogP3 : Rat := ((2339742189192766574416459852541803928995247075014700060311313615173081 : Rat) / 283712821279849943181200977889960007258004399946297675963615937064124036569)
def q11EdgeS003G003082P08LogP4 : Rat := ((310616132650121607101323130821724481824288332853109344383740798398806928794106686244793908641 : Rat) / 1864254857164204590058234468040995009570275140566172885316346365310536829701722175242532232821505441)
def q11EdgeS003G003082P08LogP5 : Rat := ((41236330356467729673104505842499505926649960392161043999308752489309374182099456204556759882553082671325876835109801 : Rat) / 12249873505125108370609438702933376858266054139763995595462071551667711394167291682807414121418634895630849630234971772865449)
def q11EdgeS003G003082P08LogP6 : Rat := ((5474393511888559894619557298245811631811776202904930206908969047991543407722305008152449783423868392914861225716788569161853168625587032561 : Rat) / 80492964958572074751572477908759778173630737273494734948387748288745973806284977794084575694430072845873952600887211659689210319430292371902449291761)
theorem q11EdgeS003G003082P08LogH6_exact : hsum (q11EdgeS003G003082P08LogY ^ 2) 6 0 = q11EdgeS003G003082P08LogH6 := by
  have hBridge1 : q11EdgeS003G003082P08LogY = N3.frac (364357741181) (2563380996733) := rfl
  have hInt2 : (2563380996733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2563380996733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6570922134411868556673289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (364357741181 : Int) * (364357741181 : Int) * (6570922134411868556673289 : Int) = (132756563558520583274761 : Int) * 2563380996733 * 2563380996733 := rfl
  have hBridge6 : (q11EdgeS003G003082P08LogY * q11EdgeS003G003082P08LogY) = N3.frac (132756563558520583274761) (6570922134411868556673289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P08LogY ^ 2) = (q11EdgeS003G003082P08LogY * q11EdgeS003G003082P08LogY) := pow_two q11EdgeS003G003082P08LogY
  have hBridge8 : (q11EdgeS003G003082P08LogY ^ 2) = N3.frac (132756563558520583274761) (6570922134411868556673289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G003082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G003082P08LogH5_exact : hsum (q11EdgeS003G003082P08LogY ^ 2) 5 1 = q11EdgeS003G003082P08LogH5 := by
  have hBridge1 : q11EdgeS003G003082P08LogY = N3.frac (364357741181) (2563380996733) := rfl
  have hInt2 : (2563380996733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2563380996733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6570922134411868556673289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (364357741181 : Int) * (364357741181 : Int) * (6570922134411868556673289 : Int) = (132756563558520583274761 : Int) * 2563380996733 * 2563380996733 := rfl
  have hBridge6 : (q11EdgeS003G003082P08LogY * q11EdgeS003G003082P08LogY) = N3.frac (132756563558520583274761) (6570922134411868556673289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P08LogY ^ 2) = (q11EdgeS003G003082P08LogY * q11EdgeS003G003082P08LogY) := pow_two q11EdgeS003G003082P08LogY
  have hBridge8 : (q11EdgeS003G003082P08LogY ^ 2) = N3.frac (132756563558520583274761) (6570922134411868556673289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6570922134411868556673289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132756563558520583274761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6570922134411868556673289 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G003082P08LogY ^ 2) * q11EdgeS003G003082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G003082P08LogY ^ 2) * q11EdgeS003G003082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G003082P08LogY ^ 2) * q11EdgeS003G003082P08LogH6)) = q11EdgeS003G003082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082P08LogY ^ 2) 5 0 q11EdgeS003G003082P08LogH6 q11EdgeS003G003082P08LogH5 q11EdgeS003G003082P08LogH6_exact hBridge32
theorem q11EdgeS003G003082P08LogH4_exact : hsum (q11EdgeS003G003082P08LogY ^ 2) 4 2 = q11EdgeS003G003082P08LogH4 := by
  have hBridge1 : q11EdgeS003G003082P08LogY = N3.frac (364357741181) (2563380996733) := rfl
  have hInt2 : (2563380996733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2563380996733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6570922134411868556673289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (364357741181 : Int) * (364357741181 : Int) * (6570922134411868556673289 : Int) = (132756563558520583274761 : Int) * 2563380996733 * 2563380996733 := rfl
  have hBridge6 : (q11EdgeS003G003082P08LogY * q11EdgeS003G003082P08LogY) = N3.frac (132756563558520583274761) (6570922134411868556673289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P08LogY ^ 2) = (q11EdgeS003G003082P08LogY * q11EdgeS003G003082P08LogY) := pow_two q11EdgeS003G003082P08LogY
  have hBridge8 : (q11EdgeS003G003082P08LogY ^ 2) = N3.frac (132756563558520583274761) (6570922134411868556673289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P08LogH4 = N3.frac (73474952550557239372879028) (650521291306774987110655611) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6570922134411868556673289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (72280143478530554123406179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132756563558520583274761 : Int) * (1 : Int) * (72280143478530554123406179 : Int) = (132756563558520583274761 : Int) * 6570922134411868556673289 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G003082P08LogY ^ 2) * q11EdgeS003G003082P08LogH5) = N3.frac (132756563558520583274761) (72280143478530554123406179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (72280143478530554123406179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (650521291306774987110655611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 72280143478530554123406179 + (132756563558520583274761 : Int) * 9) * (650521291306774987110655611 : Int) = (73474952550557239372879028 : Int) * 9 * 72280143478530554123406179 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G003082P08LogY ^ 2) * q11EdgeS003G003082P08LogH5)) = N3.frac (73474952550557239372879028) (650521291306774987110655611) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (650521291306774987110655611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (650521291306774987110655611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (73474952550557239372879028 : Int) * 650521291306774987110655611 = (73474952550557239372879028 : Int) * 650521291306774987110655611 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G003082P08LogY ^ 2) * q11EdgeS003G003082P08LogH5)) = q11EdgeS003G003082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082P08LogY ^ 2) 4 1 q11EdgeS003G003082P08LogH5 q11EdgeS003G003082P08LogH4 q11EdgeS003G003082P08LogH5_exact hBridge32
theorem q11EdgeS003G003082P08LogH3_exact : hsum (q11EdgeS003G003082P08LogY ^ 2) 3 3 = q11EdgeS003G003082P08LogH3 := by
  have hBridge1 : q11EdgeS003G003082P08LogY = N3.frac (364357741181) (2563380996733) := rfl
  have hInt2 : (2563380996733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2563380996733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6570922134411868556673289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (364357741181 : Int) * (364357741181 : Int) * (6570922134411868556673289 : Int) = (132756563558520583274761 : Int) * 2563380996733 * 2563380996733 := rfl
  have hBridge6 : (q11EdgeS003G003082P08LogY * q11EdgeS003G003082P08LogY) = N3.frac (132756563558520583274761) (6570922134411868556673289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P08LogY ^ 2) = (q11EdgeS003G003082P08LogY * q11EdgeS003G003082P08LogY) := pow_two q11EdgeS003G003082P08LogY
  have hBridge8 : (q11EdgeS003G003082P08LogY ^ 2) = N3.frac (132756563558520583274761) (6570922134411868556673289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P08LogH3 = N3.frac (4342804727411540165618477448666533032293168491960735) (29921673263677151686091160807624178059088297451722053) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082P08LogH4 = N3.frac (73474952550557239372879028) (650521291306774987110655611) := rfl
  have hInt19 : (6570922134411868556673289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (650521291306774987110655611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4274524751953878812298737258232025437012613921674579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132756563558520583274761 : Int) * (73474952550557239372879028 : Int) * (4274524751953878812298737258232025437012613921674579 : Int) = (9754282208237336188534312919215370754364938612308 : Int) * 6570922134411868556673289 * 650521291306774987110655611 := rfl
  have hBridge23 : ((q11EdgeS003G003082P08LogY ^ 2) * q11EdgeS003G003082P08LogH4) = N3.frac (9754282208237336188534312919215370754364938612308) (4274524751953878812298737258232025437012613921674579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4274524751953878812298737258232025437012613921674579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29921673263677151686091160807624178059088297451722053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4274524751953878812298737258232025437012613921674579 + (9754282208237336188534312919215370754364938612308 : Int) * 7) * (29921673263677151686091160807624178059088297451722053 : Int) = (4342804727411540165618477448666533032293168491960735 : Int) * 7 * 4274524751953878812298737258232025437012613921674579 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G003082P08LogY ^ 2) * q11EdgeS003G003082P08LogH4)) = N3.frac (4342804727411540165618477448666533032293168491960735) (29921673263677151686091160807624178059088297451722053) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29921673263677151686091160807624178059088297451722053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29921673263677151686091160807624178059088297451722053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4342804727411540165618477448666533032293168491960735 : Int) * 29921673263677151686091160807624178059088297451722053 = (4342804727411540165618477448666533032293168491960735 : Int) * 29921673263677151686091160807624178059088297451722053 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G003082P08LogY ^ 2) * q11EdgeS003G003082P08LogH4)) = q11EdgeS003G003082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082P08LogY ^ 2) 3 2 q11EdgeS003G003082P08LogH4 q11EdgeS003G003082P08LogH3 q11EdgeS003G003082P08LogH4_exact hBridge32
theorem q11EdgeS003G003082P08LogH2_exact : hsum (q11EdgeS003G003082P08LogY ^ 2) 2 4 = q11EdgeS003G003082P08LogH2 := by
  have hBridge1 : q11EdgeS003G003082P08LogY = N3.frac (364357741181) (2563380996733) := rfl
  have hInt2 : (2563380996733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2563380996733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6570922134411868556673289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (364357741181 : Int) * (364357741181 : Int) * (6570922134411868556673289 : Int) = (132756563558520583274761 : Int) * 2563380996733 * 2563380996733 := rfl
  have hBridge6 : (q11EdgeS003G003082P08LogY * q11EdgeS003G003082P08LogY) = N3.frac (132756563558520583274761) (6570922134411868556673289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P08LogY ^ 2) = (q11EdgeS003G003082P08LogY * q11EdgeS003G003082P08LogY) := pow_two q11EdgeS003G003082P08LogY
  have hBridge8 : (q11EdgeS003G003082P08LogY ^ 2) = N3.frac (132756563558520583274761) (6570922134411868556673289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P08LogH2 = N3.frac (28499380615145754223743355882045646880071215695705472695460012621725514269856) (140437846533525721874694484055530203592712177973417349601989888846741398101655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082P08LogH3 = N3.frac (4342804727411540165618477448666533032293168491960735) (29921673263677151686091160807624178059088297451722053) := rfl
  have hInt19 : (6570922134411868556673289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29921673263677151686091160807624178059088297451722053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (28087569306705144374938896811106040718542435594683469920397977769348279620331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132756563558520583274761 : Int) * (4342804727411540165618477448666533032293168491960735 : Int) * (28087569306705144374938896811106040718542435594683469920397977769348279620331 : Int) = (82362261688121969760891814187921232305756020204400555012406970475446929905 : Int) * 6570922134411868556673289 * 29921673263677151686091160807624178059088297451722053 := rfl
  have hBridge23 : ((q11EdgeS003G003082P08LogY ^ 2) * q11EdgeS003G003082P08LogH3) = N3.frac (82362261688121969760891814187921232305756020204400555012406970475446929905) (28087569306705144374938896811106040718542435594683469920397977769348279620331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28087569306705144374938896811106040718542435594683469920397977769348279620331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (140437846533525721874694484055530203592712177973417349601989888846741398101655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 28087569306705144374938896811106040718542435594683469920397977769348279620331 + (82362261688121969760891814187921232305756020204400555012406970475446929905 : Int) * 5) * (140437846533525721874694484055530203592712177973417349601989888846741398101655 : Int) = (28499380615145754223743355882045646880071215695705472695460012621725514269856 : Int) * 5 * 28087569306705144374938896811106040718542435594683469920397977769348279620331 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G003082P08LogY ^ 2) * q11EdgeS003G003082P08LogH3)) = N3.frac (28499380615145754223743355882045646880071215695705472695460012621725514269856) (140437846533525721874694484055530203592712177973417349601989888846741398101655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (140437846533525721874694484055530203592712177973417349601989888846741398101655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (140437846533525721874694484055530203592712177973417349601989888846741398101655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28499380615145754223743355882045646880071215695705472695460012621725514269856 : Int) * 140437846533525721874694484055530203592712177973417349601989888846741398101655 = (28499380615145754223743355882045646880071215695705472695460012621725514269856 : Int) * 140437846533525721874694484055530203592712177973417349601989888846741398101655 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G003082P08LogY ^ 2) * q11EdgeS003G003082P08LogH3)) = q11EdgeS003G003082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082P08LogY ^ 2) 2 3 q11EdgeS003G003082P08LogH3 q11EdgeS003G003082P08LogH2 q11EdgeS003G003082P08LogH3_exact hBridge32
theorem q11EdgeS003G003082P08LogH1_exact : hsum (q11EdgeS003G003082P08LogY ^ 2) 1 5 = q11EdgeS003G003082P08LogH1 := by
  have hBridge1 : q11EdgeS003G003082P08LogY = N3.frac (364357741181) (2563380996733) := rfl
  have hInt2 : (2563380996733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2563380996733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6570922134411868556673289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (364357741181 : Int) * (364357741181 : Int) * (6570922134411868556673289 : Int) = (132756563558520583274761 : Int) * 2563380996733 * 2563380996733 := rfl
  have hBridge6 : (q11EdgeS003G003082P08LogY * q11EdgeS003G003082P08LogY) = N3.frac (132756563558520583274761) (6570922134411868556673289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P08LogY ^ 2) = (q11EdgeS003G003082P08LogY * q11EdgeS003G003082P08LogY) := pow_two q11EdgeS003G003082P08LogY
  have hBridge8 : (q11EdgeS003G003082P08LogY ^ 2) = N3.frac (132756563558520583274761) (6570922134411868556673289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P08LogH1 = N3.frac (311385531266106824118536211743968304213891888117988288946836185757762114390608477203878534887896302181) (922806154296281272078826061680292529737286194580255578231591450828715730702352476745053455246645193295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082P08LogH2 = N3.frac (28499380615145754223743355882045646880071215695705472695460012621725514269856) (140437846533525721874694484055530203592712177973417349601989888846741398101655) := rfl
  have hInt19 : (6570922134411868556673289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (140437846533525721874694484055530203592712177973417349601989888846741398101655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (922806154296281272078826061680292529737286194580255578231591450828715730702352476745053455246645193295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132756563558520583274761 : Int) * (28499380615145754223743355882045646880071215695705472695460012621725514269856 : Int) * (922806154296281272078826061680292529737286194580255578231591450828715730702352476745053455246645193295 : Int) = (3783479834013066758927524517204127634796489924569762869639035481523537489824318288860716472347904416 : Int) * 6570922134411868556673289 * 140437846533525721874694484055530203592712177973417349601989888846741398101655 := rfl
  have hBridge23 : ((q11EdgeS003G003082P08LogY ^ 2) * q11EdgeS003G003082P08LogH2) = N3.frac (3783479834013066758927524517204127634796489924569762869639035481523537489824318288860716472347904416) (922806154296281272078826061680292529737286194580255578231591450828715730702352476745053455246645193295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (922806154296281272078826061680292529737286194580255578231591450828715730702352476745053455246645193295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (922806154296281272078826061680292529737286194580255578231591450828715730702352476745053455246645193295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 922806154296281272078826061680292529737286194580255578231591450828715730702352476745053455246645193295 + (3783479834013066758927524517204127634796489924569762869639035481523537489824318288860716472347904416 : Int) * 3) * (922806154296281272078826061680292529737286194580255578231591450828715730702352476745053455246645193295 : Int) = (311385531266106824118536211743968304213891888117988288946836185757762114390608477203878534887896302181 : Int) * 3 * 922806154296281272078826061680292529737286194580255578231591450828715730702352476745053455246645193295 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G003082P08LogY ^ 2) * q11EdgeS003G003082P08LogH2)) = N3.frac (311385531266106824118536211743968304213891888117988288946836185757762114390608477203878534887896302181) (922806154296281272078826061680292529737286194580255578231591450828715730702352476745053455246645193295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (922806154296281272078826061680292529737286194580255578231591450828715730702352476745053455246645193295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (922806154296281272078826061680292529737286194580255578231591450828715730702352476745053455246645193295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (311385531266106824118536211743968304213891888117988288946836185757762114390608477203878534887896302181 : Int) * 922806154296281272078826061680292529737286194580255578231591450828715730702352476745053455246645193295 = (311385531266106824118536211743968304213891888117988288946836185757762114390608477203878534887896302181 : Int) * 922806154296281272078826061680292529737286194580255578231591450828715730702352476745053455246645193295 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G003082P08LogY ^ 2) * q11EdgeS003G003082P08LogH2)) = q11EdgeS003G003082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082P08LogY ^ 2) 1 4 q11EdgeS003G003082P08LogH2 q11EdgeS003G003082P08LogH1 q11EdgeS003G003082P08LogH2_exact hBridge32
theorem q11EdgeS003G003082P08LogH0_exact : hsum (q11EdgeS003G003082P08LogY ^ 2) 0 6 = q11EdgeS003G003082P08LogH0 := by
  have hBridge1 : q11EdgeS003G003082P08LogY = N3.frac (364357741181) (2563380996733) := rfl
  have hInt2 : (2563380996733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2563380996733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6570922134411868556673289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (364357741181 : Int) * (364357741181 : Int) * (6570922134411868556673289 : Int) = (132756563558520583274761 : Int) * 2563380996733 * 2563380996733 := rfl
  have hBridge6 : (q11EdgeS003G003082P08LogY * q11EdgeS003G003082P08LogY) = N3.frac (132756563558520583274761) (6570922134411868556673289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P08LogY ^ 2) = (q11EdgeS003G003082P08LogY * q11EdgeS003G003082P08LogY) := pow_two q11EdgeS003G003082P08LogY
  have hBridge8 : (q11EdgeS003G003082P08LogY ^ 2) = N3.frac (132756563558520583274761) (6570922134411868556673289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P08LogH0 = N3.frac (6105025858109661252358561841517361096081557255181351212753301020821693171725162654041664567388147401687018083331320594974950996) (6063687385036928643451672157952021544841696799183177819753725418075517140112809382989669990102224273337270566966311027568397255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082P08LogH1 = N3.frac (311385531266106824118536211743968304213891888117988288946836185757762114390608477203878534887896302181) (922806154296281272078826061680292529737286194580255578231591450828715730702352476745053455246645193295) := rfl
  have hInt19 : (6570922134411868556673289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (922806154296281272078826061680292529737286194580255578231591450828715730702352476745053455246645193295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6063687385036928643451672157952021544841696799183177819753725418075517140112809382989669990102224273337270566966311027568397255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132756563558520583274761 : Int) * (311385531266106824118536211743968304213891888117988288946836185757762114390608477203878534887896302181 : Int) * (6063687385036928643451672157952021544841696799183177819753725418075517140112809382989669990102224273337270566966311027568397255 : Int) = (41338473072732608906889683565339551239860455998173392999575602746176031612353271051994577285923128349747516365009567406553741 : Int) * 6570922134411868556673289 * 922806154296281272078826061680292529737286194580255578231591450828715730702352476745053455246645193295 := rfl
  have hBridge23 : ((q11EdgeS003G003082P08LogY ^ 2) * q11EdgeS003G003082P08LogH1) = N3.frac (41338473072732608906889683565339551239860455998173392999575602746176031612353271051994577285923128349747516365009567406553741) (6063687385036928643451672157952021544841696799183177819753725418075517140112809382989669990102224273337270566966311027568397255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6063687385036928643451672157952021544841696799183177819753725418075517140112809382989669990102224273337270566966311027568397255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6063687385036928643451672157952021544841696799183177819753725418075517140112809382989669990102224273337270566966311027568397255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6063687385036928643451672157952021544841696799183177819753725418075517140112809382989669990102224273337270566966311027568397255 + (41338473072732608906889683565339551239860455998173392999575602746176031612353271051994577285923128349747516365009567406553741 : Int) * 1) * (6063687385036928643451672157952021544841696799183177819753725418075517140112809382989669990102224273337270566966311027568397255 : Int) = (6105025858109661252358561841517361096081557255181351212753301020821693171725162654041664567388147401687018083331320594974950996 : Int) * 1 * 6063687385036928643451672157952021544841696799183177819753725418075517140112809382989669990102224273337270566966311027568397255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G003082P08LogY ^ 2) * q11EdgeS003G003082P08LogH1)) = N3.frac (6105025858109661252358561841517361096081557255181351212753301020821693171725162654041664567388147401687018083331320594974950996) (6063687385036928643451672157952021544841696799183177819753725418075517140112809382989669990102224273337270566966311027568397255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6063687385036928643451672157952021544841696799183177819753725418075517140112809382989669990102224273337270566966311027568397255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6063687385036928643451672157952021544841696799183177819753725418075517140112809382989669990102224273337270566966311027568397255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6105025858109661252358561841517361096081557255181351212753301020821693171725162654041664567388147401687018083331320594974950996 : Int) * 6063687385036928643451672157952021544841696799183177819753725418075517140112809382989669990102224273337270566966311027568397255 = (6105025858109661252358561841517361096081557255181351212753301020821693171725162654041664567388147401687018083331320594974950996 : Int) * 6063687385036928643451672157952021544841696799183177819753725418075517140112809382989669990102224273337270566966311027568397255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G003082P08LogY ^ 2) * q11EdgeS003G003082P08LogH1)) = q11EdgeS003G003082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082P08LogY ^ 2) 0 5 q11EdgeS003G003082P08LogH1 q11EdgeS003G003082P08LogH0 q11EdgeS003G003082P08LogH1_exact hBridge32
theorem q11EdgeS003G003082P08LogP0_exact : (q11EdgeS003G003082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G003082P08LogP0 := by
  have hBridge1 : q11EdgeS003G003082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G003082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G003082P08LogP1_exact : (q11EdgeS003G003082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G003082P08LogP1 := by
  have hBridge1 : q11EdgeS003G003082P08LogP1 = N3.frac (132756563558520583274761) (6570922134411868556673289) := rfl
  have hBridge2 : q11EdgeS003G003082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G003082P08LogY = N3.frac (364357741181) (2563380996733) := rfl
  have hInt4 : (2563380996733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2563380996733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6570922134411868556673289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (364357741181 : Int) * (364357741181 : Int) * (6570922134411868556673289 : Int) = (132756563558520583274761 : Int) * 2563380996733 * 2563380996733 := rfl
  have hBridge8 : (q11EdgeS003G003082P08LogY * q11EdgeS003G003082P08LogY) = N3.frac (132756563558520583274761) (6570922134411868556673289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P08LogY ^ 2) = (q11EdgeS003G003082P08LogY * q11EdgeS003G003082P08LogY) := pow_two q11EdgeS003G003082P08LogY
  have hBridge10 : (q11EdgeS003G003082P08LogY ^ 2) = N3.frac (132756563558520583274761) (6570922134411868556673289) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6570922134411868556673289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6570922134411868556673289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (132756563558520583274761 : Int) * (6570922134411868556673289 : Int) = (132756563558520583274761 : Int) * 1 * 6570922134411868556673289 := rfl
  have hBridge15 : (q11EdgeS003G003082P08LogP0 * (q11EdgeS003G003082P08LogY ^ 2)) = N3.frac (132756563558520583274761) (6570922134411868556673289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6570922134411868556673289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6570922134411868556673289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (132756563558520583274761 : Int) * 6570922134411868556673289 = (132756563558520583274761 : Int) * 6570922134411868556673289 := rfl
  have hBridge19 : (q11EdgeS003G003082P08LogP0 * (q11EdgeS003G003082P08LogY ^ 2)) = q11EdgeS003G003082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P08LogY ^ 2) 0 q11EdgeS003G003082P08LogP0 q11EdgeS003G003082P08LogP1 q11EdgeS003G003082P08LogP0_exact hBridge19
theorem q11EdgeS003G003082P08LogP2_exact : (q11EdgeS003G003082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G003082P08LogP2 := by
  have hBridge1 : q11EdgeS003G003082P08LogP2 = N3.frac (17624305167867515312570351954465236886819607121) (43177017696503826386855931901333590272854686077521) := rfl
  have hBridge2 : q11EdgeS003G003082P08LogP1 = N3.frac (132756563558520583274761) (6570922134411868556673289) := rfl
  have hBridge3 : q11EdgeS003G003082P08LogY = N3.frac (364357741181) (2563380996733) := rfl
  have hInt4 : (2563380996733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2563380996733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6570922134411868556673289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (364357741181 : Int) * (364357741181 : Int) * (6570922134411868556673289 : Int) = (132756563558520583274761 : Int) * 2563380996733 * 2563380996733 := rfl
  have hBridge8 : (q11EdgeS003G003082P08LogY * q11EdgeS003G003082P08LogY) = N3.frac (132756563558520583274761) (6570922134411868556673289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P08LogY ^ 2) = (q11EdgeS003G003082P08LogY * q11EdgeS003G003082P08LogY) := pow_two q11EdgeS003G003082P08LogY
  have hBridge10 : (q11EdgeS003G003082P08LogY ^ 2) = N3.frac (132756563558520583274761) (6570922134411868556673289) := hBridge9.trans hBridge8
  have hInt11 : (6570922134411868556673289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6570922134411868556673289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (43177017696503826386855931901333590272854686077521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (132756563558520583274761 : Int) * (132756563558520583274761 : Int) * (43177017696503826386855931901333590272854686077521 : Int) = (17624305167867515312570351954465236886819607121 : Int) * 6570922134411868556673289 * 6570922134411868556673289 := rfl
  have hBridge15 : (q11EdgeS003G003082P08LogP1 * (q11EdgeS003G003082P08LogY ^ 2)) = N3.frac (17624305167867515312570351954465236886819607121) (43177017696503826386855931901333590272854686077521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (43177017696503826386855931901333590272854686077521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (43177017696503826386855931901333590272854686077521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17624305167867515312570351954465236886819607121 : Int) * 43177017696503826386855931901333590272854686077521 = (17624305167867515312570351954465236886819607121 : Int) * 43177017696503826386855931901333590272854686077521 := rfl
  have hBridge19 : (q11EdgeS003G003082P08LogP1 * (q11EdgeS003G003082P08LogY ^ 2)) = q11EdgeS003G003082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P08LogY ^ 2) 1 q11EdgeS003G003082P08LogP1 q11EdgeS003G003082P08LogP2 q11EdgeS003G003082P08LogP1_exact hBridge19
theorem q11EdgeS003G003082P08LogP3_exact : (q11EdgeS003G003082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G003082P08LogP3 := by
  have hBridge1 : q11EdgeS003G003082P08LogP3 = N3.frac (2339742189192766574416459852541803928995247075014700060311313615173081) (283712821279849943181200977889960007258004399946297675963615937064124036569) := rfl
  have hBridge2 : q11EdgeS003G003082P08LogP2 = N3.frac (17624305167867515312570351954465236886819607121) (43177017696503826386855931901333590272854686077521) := rfl
  have hBridge3 : q11EdgeS003G003082P08LogY = N3.frac (364357741181) (2563380996733) := rfl
  have hInt4 : (2563380996733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2563380996733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6570922134411868556673289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (364357741181 : Int) * (364357741181 : Int) * (6570922134411868556673289 : Int) = (132756563558520583274761 : Int) * 2563380996733 * 2563380996733 := rfl
  have hBridge8 : (q11EdgeS003G003082P08LogY * q11EdgeS003G003082P08LogY) = N3.frac (132756563558520583274761) (6570922134411868556673289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P08LogY ^ 2) = (q11EdgeS003G003082P08LogY * q11EdgeS003G003082P08LogY) := pow_two q11EdgeS003G003082P08LogY
  have hBridge10 : (q11EdgeS003G003082P08LogY ^ 2) = N3.frac (132756563558520583274761) (6570922134411868556673289) := hBridge9.trans hBridge8
  have hInt11 : (43177017696503826386855931901333590272854686077521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6570922134411868556673289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (283712821279849943181200977889960007258004399946297675963615937064124036569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17624305167867515312570351954465236886819607121 : Int) * (132756563558520583274761 : Int) * (283712821279849943181200977889960007258004399946297675963615937064124036569 : Int) = (2339742189192766574416459852541803928995247075014700060311313615173081 : Int) * 43177017696503826386855931901333590272854686077521 * 6570922134411868556673289 := rfl
  have hBridge15 : (q11EdgeS003G003082P08LogP2 * (q11EdgeS003G003082P08LogY ^ 2)) = N3.frac (2339742189192766574416459852541803928995247075014700060311313615173081) (283712821279849943181200977889960007258004399946297675963615937064124036569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (283712821279849943181200977889960007258004399946297675963615937064124036569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (283712821279849943181200977889960007258004399946297675963615937064124036569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2339742189192766574416459852541803928995247075014700060311313615173081 : Int) * 283712821279849943181200977889960007258004399946297675963615937064124036569 = (2339742189192766574416459852541803928995247075014700060311313615173081 : Int) * 283712821279849943181200977889960007258004399946297675963615937064124036569 := rfl
  have hBridge19 : (q11EdgeS003G003082P08LogP2 * (q11EdgeS003G003082P08LogY ^ 2)) = q11EdgeS003G003082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P08LogY ^ 2) 2 q11EdgeS003G003082P08LogP2 q11EdgeS003G003082P08LogP3 q11EdgeS003G003082P08LogP2_exact hBridge19
theorem q11EdgeS003G003082P08LogP4_exact : (q11EdgeS003G003082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G003082P08LogP4 := by
  have hBridge1 : q11EdgeS003G003082P08LogP4 = N3.frac (310616132650121607101323130821724481824288332853109344383740798398806928794106686244793908641) (1864254857164204590058234468040995009570275140566172885316346365310536829701722175242532232821505441) := rfl
  have hBridge2 : q11EdgeS003G003082P08LogP3 = N3.frac (2339742189192766574416459852541803928995247075014700060311313615173081) (283712821279849943181200977889960007258004399946297675963615937064124036569) := rfl
  have hBridge3 : q11EdgeS003G003082P08LogY = N3.frac (364357741181) (2563380996733) := rfl
  have hInt4 : (2563380996733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2563380996733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6570922134411868556673289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (364357741181 : Int) * (364357741181 : Int) * (6570922134411868556673289 : Int) = (132756563558520583274761 : Int) * 2563380996733 * 2563380996733 := rfl
  have hBridge8 : (q11EdgeS003G003082P08LogY * q11EdgeS003G003082P08LogY) = N3.frac (132756563558520583274761) (6570922134411868556673289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P08LogY ^ 2) = (q11EdgeS003G003082P08LogY * q11EdgeS003G003082P08LogY) := pow_two q11EdgeS003G003082P08LogY
  have hBridge10 : (q11EdgeS003G003082P08LogY ^ 2) = N3.frac (132756563558520583274761) (6570922134411868556673289) := hBridge9.trans hBridge8
  have hInt11 : (283712821279849943181200977889960007258004399946297675963615937064124036569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6570922134411868556673289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1864254857164204590058234468040995009570275140566172885316346365310536829701722175242532232821505441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2339742189192766574416459852541803928995247075014700060311313615173081 : Int) * (132756563558520583274761 : Int) * (1864254857164204590058234468040995009570275140566172885316346365310536829701722175242532232821505441 : Int) = (310616132650121607101323130821724481824288332853109344383740798398806928794106686244793908641 : Int) * 283712821279849943181200977889960007258004399946297675963615937064124036569 * 6570922134411868556673289 := rfl
  have hBridge15 : (q11EdgeS003G003082P08LogP3 * (q11EdgeS003G003082P08LogY ^ 2)) = N3.frac (310616132650121607101323130821724481824288332853109344383740798398806928794106686244793908641) (1864254857164204590058234468040995009570275140566172885316346365310536829701722175242532232821505441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1864254857164204590058234468040995009570275140566172885316346365310536829701722175242532232821505441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1864254857164204590058234468040995009570275140566172885316346365310536829701722175242532232821505441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (310616132650121607101323130821724481824288332853109344383740798398806928794106686244793908641 : Int) * 1864254857164204590058234468040995009570275140566172885316346365310536829701722175242532232821505441 = (310616132650121607101323130821724481824288332853109344383740798398806928794106686244793908641 : Int) * 1864254857164204590058234468040995009570275140566172885316346365310536829701722175242532232821505441 := rfl
  have hBridge19 : (q11EdgeS003G003082P08LogP3 * (q11EdgeS003G003082P08LogY ^ 2)) = q11EdgeS003G003082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P08LogY ^ 2) 3 q11EdgeS003G003082P08LogP3 q11EdgeS003G003082P08LogP4 q11EdgeS003G003082P08LogP3_exact hBridge19
theorem q11EdgeS003G003082P08LogP5_exact : (q11EdgeS003G003082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G003082P08LogP5 := by
  have hBridge1 : q11EdgeS003G003082P08LogP5 = N3.frac (41236330356467729673104505842499505926649960392161043999308752489309374182099456204556759882553082671325876835109801) (12249873505125108370609438702933376858266054139763995595462071551667711394167291682807414121418634895630849630234971772865449) := rfl
  have hBridge2 : q11EdgeS003G003082P08LogP4 = N3.frac (310616132650121607101323130821724481824288332853109344383740798398806928794106686244793908641) (1864254857164204590058234468040995009570275140566172885316346365310536829701722175242532232821505441) := rfl
  have hBridge3 : q11EdgeS003G003082P08LogY = N3.frac (364357741181) (2563380996733) := rfl
  have hInt4 : (2563380996733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2563380996733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6570922134411868556673289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (364357741181 : Int) * (364357741181 : Int) * (6570922134411868556673289 : Int) = (132756563558520583274761 : Int) * 2563380996733 * 2563380996733 := rfl
  have hBridge8 : (q11EdgeS003G003082P08LogY * q11EdgeS003G003082P08LogY) = N3.frac (132756563558520583274761) (6570922134411868556673289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P08LogY ^ 2) = (q11EdgeS003G003082P08LogY * q11EdgeS003G003082P08LogY) := pow_two q11EdgeS003G003082P08LogY
  have hBridge10 : (q11EdgeS003G003082P08LogY ^ 2) = N3.frac (132756563558520583274761) (6570922134411868556673289) := hBridge9.trans hBridge8
  have hInt11 : (1864254857164204590058234468040995009570275140566172885316346365310536829701722175242532232821505441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6570922134411868556673289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12249873505125108370609438702933376858266054139763995595462071551667711394167291682807414121418634895630849630234971772865449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (310616132650121607101323130821724481824288332853109344383740798398806928794106686244793908641 : Int) * (132756563558520583274761 : Int) * (12249873505125108370609438702933376858266054139763995595462071551667711394167291682807414121418634895630849630234971772865449 : Int) = (41236330356467729673104505842499505926649960392161043999308752489309374182099456204556759882553082671325876835109801 : Int) * 1864254857164204590058234468040995009570275140566172885316346365310536829701722175242532232821505441 * 6570922134411868556673289 := rfl
  have hBridge15 : (q11EdgeS003G003082P08LogP4 * (q11EdgeS003G003082P08LogY ^ 2)) = N3.frac (41236330356467729673104505842499505926649960392161043999308752489309374182099456204556759882553082671325876835109801) (12249873505125108370609438702933376858266054139763995595462071551667711394167291682807414121418634895630849630234971772865449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12249873505125108370609438702933376858266054139763995595462071551667711394167291682807414121418634895630849630234971772865449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12249873505125108370609438702933376858266054139763995595462071551667711394167291682807414121418634895630849630234971772865449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41236330356467729673104505842499505926649960392161043999308752489309374182099456204556759882553082671325876835109801 : Int) * 12249873505125108370609438702933376858266054139763995595462071551667711394167291682807414121418634895630849630234971772865449 = (41236330356467729673104505842499505926649960392161043999308752489309374182099456204556759882553082671325876835109801 : Int) * 12249873505125108370609438702933376858266054139763995595462071551667711394167291682807414121418634895630849630234971772865449 := rfl
  have hBridge19 : (q11EdgeS003G003082P08LogP4 * (q11EdgeS003G003082P08LogY ^ 2)) = q11EdgeS003G003082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P08LogY ^ 2) 4 q11EdgeS003G003082P08LogP4 q11EdgeS003G003082P08LogP5 q11EdgeS003G003082P08LogP4_exact hBridge19
theorem q11EdgeS003G003082P08LogP6_exact : (q11EdgeS003G003082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G003082P08LogP6 := by
  have hBridge1 : q11EdgeS003G003082P08LogP6 = N3.frac (5474393511888559894619557298245811631811776202904930206908969047991543407722305008152449783423868392914861225716788569161853168625587032561) (80492964958572074751572477908759778173630737273494734948387748288745973806284977794084575694430072845873952600887211659689210319430292371902449291761) := rfl
  have hBridge2 : q11EdgeS003G003082P08LogP5 = N3.frac (41236330356467729673104505842499505926649960392161043999308752489309374182099456204556759882553082671325876835109801) (12249873505125108370609438702933376858266054139763995595462071551667711394167291682807414121418634895630849630234971772865449) := rfl
  have hBridge3 : q11EdgeS003G003082P08LogY = N3.frac (364357741181) (2563380996733) := rfl
  have hInt4 : (2563380996733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2563380996733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6570922134411868556673289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (364357741181 : Int) * (364357741181 : Int) * (6570922134411868556673289 : Int) = (132756563558520583274761 : Int) * 2563380996733 * 2563380996733 := rfl
  have hBridge8 : (q11EdgeS003G003082P08LogY * q11EdgeS003G003082P08LogY) = N3.frac (132756563558520583274761) (6570922134411868556673289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P08LogY ^ 2) = (q11EdgeS003G003082P08LogY * q11EdgeS003G003082P08LogY) := pow_two q11EdgeS003G003082P08LogY
  have hBridge10 : (q11EdgeS003G003082P08LogY ^ 2) = N3.frac (132756563558520583274761) (6570922134411868556673289) := hBridge9.trans hBridge8
  have hInt11 : (12249873505125108370609438702933376858266054139763995595462071551667711394167291682807414121418634895630849630234971772865449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6570922134411868556673289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (80492964958572074751572477908759778173630737273494734948387748288745973806284977794084575694430072845873952600887211659689210319430292371902449291761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41236330356467729673104505842499505926649960392161043999308752489309374182099456204556759882553082671325876835109801 : Int) * (132756563558520583274761 : Int) * (80492964958572074751572477908759778173630737273494734948387748288745973806284977794084575694430072845873952600887211659689210319430292371902449291761 : Int) = (5474393511888559894619557298245811631811776202904930206908969047991543407722305008152449783423868392914861225716788569161853168625587032561 : Int) * 12249873505125108370609438702933376858266054139763995595462071551667711394167291682807414121418634895630849630234971772865449 * 6570922134411868556673289 := rfl
  have hBridge15 : (q11EdgeS003G003082P08LogP5 * (q11EdgeS003G003082P08LogY ^ 2)) = N3.frac (5474393511888559894619557298245811631811776202904930206908969047991543407722305008152449783423868392914861225716788569161853168625587032561) (80492964958572074751572477908759778173630737273494734948387748288745973806284977794084575694430072845873952600887211659689210319430292371902449291761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (80492964958572074751572477908759778173630737273494734948387748288745973806284977794084575694430072845873952600887211659689210319430292371902449291761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (80492964958572074751572477908759778173630737273494734948387748288745973806284977794084575694430072845873952600887211659689210319430292371902449291761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5474393511888559894619557298245811631811776202904930206908969047991543407722305008152449783423868392914861225716788569161853168625587032561 : Int) * 80492964958572074751572477908759778173630737273494734948387748288745973806284977794084575694430072845873952600887211659689210319430292371902449291761 = (5474393511888559894619557298245811631811776202904930206908969047991543407722305008152449783423868392914861225716788569161853168625587032561 : Int) * 80492964958572074751572477908759778173630737273494734948387748288745973806284977794084575694430072845873952600887211659689210319430292371902449291761 := rfl
  have hBridge19 : (q11EdgeS003G003082P08LogP5 * (q11EdgeS003G003082P08LogY ^ 2)) = q11EdgeS003G003082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P08LogY ^ 2) 5 q11EdgeS003G003082P08LogP5 q11EdgeS003G003082P08LogP6 q11EdgeS003G003082P08LogP5_exact hBridge19
def q11EdgeS003G003082P08LogPositive : QI := ⟨((78674750841 : Rat) / 274877906944), ((314699003409 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G003082P08LogPositive_exact : logPos q11EdgeS003G003082P08LogArgument q11EdgeS003G003082P08LogK = q11EdgeS003G003082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G003082P08LogArgument q11EdgeS003G003082P08LogK q11EdgeS003G003082P08LogDown q11EdgeS003G003082P08LogUp q11EdgeS003G003082P08LogY q11EdgeS003G003082P08LogH0 q11EdgeS003G003082P08LogP6 q11EdgeS003G003082P08LogPositive
    q11EdgeS003G003082P08LogDown_exact q11EdgeS003G003082P08LogUp_exact q11EdgeS003G003082P08LogY_exact q11EdgeS003G003082P08LogH0_exact q11EdgeS003G003082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082P08LogDown = N3.frac (1463869368957) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G003082P08LogUp = N3.frac (731934684479) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G003082P08LogY = N3.frac (364357741181) (2563380996733) := rfl
  have hBridge7 : q11EdgeS003G003082P08LogH0 = N3.frac (6105025858109661252358561841517361096081557255181351212753301020821693171725162654041664567388147401687018083331320594974950996) (6063687385036928643451672157952021544841696799183177819753725418075517140112809382989669990102224273337270566966311027568397255) := rfl
  have hBridge8 : q11EdgeS003G003082P08LogP6 = N3.frac (5474393511888559894619557298245811631811776202904930206908969047991543407722305008152449783423868392914861225716788569161853168625587032561) (80492964958572074751572477908759778173630737273494734948387748288745973806284977794084575694430072845873952600887211659689210319430292371902449291761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1463869368957 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1463869368956 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G003082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2563380996733 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2563380996732 rfl
  have hInt15 : (0 : Int) * 2563380996733 ≤ (364357741181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 364357741181 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G003082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2563380996733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6063687385036928643451672157952021544841696799183177819753725418075517140112809382989669990102224273337270566966311027568397255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (15543541012933280496064144949766597999608599195789150099846682478776416261286798932228894994670977902347599262227806385880367596853201167915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (364357741181 : Int) * (6105025858109661252358561841517361096081557255181351212753301020821693171725162654041664567388147401687018083331320594974950996 : Int) * (15543541012933280496064144949766597999608599195789150099846682478776416261286798932228894994670977902347599262227806385880367596853201167915 : Int) = (2224413431512432384502445201260965394564202511650799536394227719747933572613631801566439862034828944150956177574099999614818124178726166276 : Int) * 2563380996733 * 6063687385036928643451672157952021544841696799183177819753725418075517140112809382989669990102224273337270566966311027568397255 := rfl
  have hBridge21 : (q11EdgeS003G003082P08LogY * q11EdgeS003G003082P08LogH0) = N3.frac (2224413431512432384502445201260965394564202511650799536394227719747933572613631801566439862034828944150956177574099999614818124178726166276) (15543541012933280496064144949766597999608599195789150099846682478776416261286798932228894994670977902347599262227806385880367596853201167915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (15543541012933280496064144949766597999608599195789150099846682478776416261286798932228894994670977902347599262227806385880367596853201167915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (15543541012933280496064144949766597999608599195789150099846682478776416261286798932228894994670977902347599262227806385880367596853201167915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (2224413431512432384502445201260965394564202511650799536394227719747933572613631801566439862034828944150956177574099999614818124178726166276 : Int) * (15543541012933280496064144949766597999608599195789150099846682478776416261286798932228894994670977902347599262227806385880367596853201167915 : Int) = (4448826863024864769004890402521930789128405023301599072788455439495867145227263603132879724069657888301912355148199999229636248357452332552 : Int) * 1 * 15543541012933280496064144949766597999608599195789150099846682478776416261286798932228894994670977902347599262227806385880367596853201167915 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G003082P08LogY * q11EdgeS003G003082P08LogH0)) = N3.frac (4448826863024864769004890402521930789128405023301599072788455439495867145227263603132879724069657888301912355148199999229636248357452332552) (15543541012933280496064144949766597999608599195789150099846682478776416261286798932228894994670977902347599262227806385880367596853201167915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2563380996733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (80492964958572074751572477908759778173630737273494734948387748288745973806284977794084575694430072845873952600887211659689210319430292371902449291761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (206334136745498927029105641780847263606581537649616588494225835519771169422195496237645291274889545768026170504544658364327267145626892177000907188958302104816813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (364357741181 : Int) * (5474393511888559894619557298245811631811776202904930206908969047991543407722305008152449783423868392914861225716788569161853168625587032561 : Int) * (206334136745498927029105641780847263606581537649616588494225835519771169422195496237645291274889545768026170504544658364327267145626892177000907188958302104816813 : Int) = (1994637654327637552598609292535047059860954419845929500677806922415642740827610364881150393179853343923479420648250070689173814912406389504050657594541 : Int) * 2563380996733 * 80492964958572074751572477908759778173630737273494734948387748288745973806284977794084575694430072845873952600887211659689210319430292371902449291761 := rfl
  have hBridge31 : (q11EdgeS003G003082P08LogY * q11EdgeS003G003082P08LogP6) = N3.frac (1994637654327637552598609292535047059860954419845929500677806922415642740827610364881150393179853343923479420648250070689173814912406389504050657594541) (206334136745498927029105641780847263606581537649616588494225835519771169422195496237645291274889545768026170504544658364327267145626892177000907188958302104816813) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2563380996733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2563380996733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6570922134411868556673289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (364357741181 : Int) * (364357741181 : Int) * (6570922134411868556673289 : Int) = (132756563558520583274761 : Int) * 2563380996733 * 2563380996733 := rfl
  have hBridge36 : (q11EdgeS003G003082P08LogY * q11EdgeS003G003082P08LogY) = N3.frac (132756563558520583274761) (6570922134411868556673289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G003082P08LogY ^ 2) = (q11EdgeS003G003082P08LogY * q11EdgeS003G003082P08LogY) := pow_two q11EdgeS003G003082P08LogY
  have hBridge38 : (q11EdgeS003G003082P08LogY ^ 2) = N3.frac (132756563558520583274761) (6570922134411868556673289) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6570922134411868556673289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6570922134411868556673289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6570922134411868556673289 - (132756563558520583274761 : Int) * 1) * (6570922134411868556673289 : Int) = (6438165570853347973398528 : Int) * 1 * 6570922134411868556673289 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G003082P08LogY ^ 2)) = N3.frac (6438165570853347973398528) (6570922134411868556673289) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (206334136745498927029105641780847263606581537649616588494225835519771169422195496237645291274889545768026170504544658364327267145626892177000907188958302104816813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6570922134411868556673289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (202165435552755596807547912192799470217187720409842082499149677993892831144313054126593880755737819656001570912252153178800595724057597648840067109879213012811776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6438165570853347973398528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1994637654327637552598609292535047059860954419845929500677806922415642740827610364881150393179853343923479420648250070689173814912406389504050657594541 : Int) * 6570922134411868556673289 * (202165435552755596807547912192799470217187720409842082499149677993892831144313054126593880755737819656001570912252153178800595724057597648840067109879213012811776 : Int) = (1994637654327637552598609292535047059860954419845929500677806922415642740827610364881150393179853343923479420648250070689173814912406389504050657594541 : Int) * 206334136745498927029105641780847263606581537649616588494225835519771169422195496237645291274889545768026170504544658364327267145626892177000907188958302104816813 * (6438165570853347973398528 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G003082P08LogY * q11EdgeS003G003082P08LogP6) / ((1 : Rat) - (q11EdgeS003G003082P08LogY ^ 2))) = N3.frac (1994637654327637552598609292535047059860954419845929500677806922415642740827610364881150393179853343923479420648250070689173814912406389504050657594541) (202165435552755596807547912192799470217187720409842082499149677993892831144313054126593880755737819656001570912252153178800595724057597648840067109879213012811776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (202165435552755596807547912192799470217187720409842082499149677993892831144313054126593880755737819656001570912252153178800595724057597648840067109879213012811776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (101082717776377798403773956096399735108593860204921041249574838996946415572156527063296940377868909828000785456126076589400297862028798824420033554939606506405888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1994637654327637552598609292535047059860954419845929500677806922415642740827610364881150393179853343923479420648250070689173814912406389504050657594541 : Int) * (101082717776377798403773956096399735108593860204921041249574838996946415572156527063296940377868909828000785456126076589400297862028798824420033554939606506405888 : Int) = (1994637654327637552598609292535047059860954419845929500677806922415642740827610364881150393179853343923479420648250070689173814912406389504050657594541 : Int) * 1 * 202165435552755596807547912192799470217187720409842082499149677993892831144313054126593880755737819656001570912252153178800595724057597648840067109879213012811776 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G003082P08LogY * q11EdgeS003G003082P08LogP6) / ((1 : Rat) - (q11EdgeS003G003082P08LogY ^ 2)))) = N3.frac (1994637654327637552598609292535047059860954419845929500677806922415642740827610364881150393179853343923479420648250070689173814912406389504050657594541) (101082717776377798403773956096399735108593860204921041249574838996946415572156527063296940377868909828000785456126076589400297862028798824420033554939606506405888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS003G003082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS003G003082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS003G003082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G003082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((731934684479 : Int) * 1099511627776 - (1463869368957 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G003082P08LogUp - q11EdgeS003G003082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1463869368957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1463869368957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1463869368957 : Int) = (1 : Int) * 1099511627776 * (1463869368957 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G003082P08LogUp - q11EdgeS003G003082P08LogDown) / q11EdgeS003G003082P08LogDown) = N3.frac (1) (1463869368957) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (15543541012933280496064144949766597999608599195789150099846682478776416261286798932228894994670977902347599262227806385880367596853201167915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (101082717776377798403773956096399735108593860204921041249574838996946415572156527063296940377868909828000785456126076589400297862028798824420033554939606506405888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (16678648433102336736622702755905956292917986933811971806179848434496158569405826965443995162348370121620129600260802637251049147234751806029305536565035073556971520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((4448826863024864769004890402521930789128405023301599072788455439495867145227263603132879724069657888301912355148199999229636248357452332552 : Int) * 101082717776377798403773956096399735108593860204921041249574838996946415572156527063296940377868909828000785456126076589400297862028798824420033554939606506405888 - (1994637654327637552598609292535047059860954419845929500677806922415642740827610364881150393179853343923479420648250070689173814912406389504050657594541 : Int) * 15543541012933280496064144949766597999608599195789150099846682478776416261286798932228894994670977902347599262227806385880367596853201167915) * (16678648433102336736622702755905956292917986933811971806179848434496158569405826965443995162348370121620129600260802637251049147234751806029305536565035073556971520 : Int) = (4773713989706582753248687740894087089270159271676388816268381638653254790146621996872217845824547180052200873341406465878510026471725014490889885207293288210781311 : Int) * 15543541012933280496064144949766597999608599195789150099846682478776416261286798932228894994670977902347599262227806385880367596853201167915 * 101082717776377798403773956096399735108593860204921041249574838996946415572156527063296940377868909828000785456126076589400297862028798824420033554939606506405888 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G003082P08LogY * q11EdgeS003G003082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G003082P08LogY * q11EdgeS003G003082P08LogP6) / ((1 : Rat) - (q11EdgeS003G003082P08LogY ^ 2))))) = N3.frac (4773713989706582753248687740894087089270159271676388816268381638653254790146621996872217845824547180052200873341406465878510026471725014490889885207293288210781311) (16678648433102336736622702755905956292917986933811971806179848434496158569405826965443995162348370121620129600260802637251049147234751806029305536565035073556971520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G003082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (16678648433102336736622702755905956292917986933811971806179848434496158569405826965443995162348370121620129600260802637251049147234751806029305536565035073556971520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (16678648433102336736622702755905956292917986933811971806179848434496158569405826965443995162348370121620129600260802637251049147234751806029305536565035073556971520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((4773713989706582753248687740894087089270159271676388816268381638653254790146621996872217845824547180052200873341406465878510026471725014490889885207293288210781311 : Int) * 1 + (0 : Int) * 16678648433102336736622702755905956292917986933811971806179848434496158569405826965443995162348370121620129600260802637251049147234751806029305536565035073556971520) * (16678648433102336736622702755905956292917986933811971806179848434496158569405826965443995162348370121620129600260802637251049147234751806029305536565035073556971520 : Int) = (4773713989706582753248687740894087089270159271676388816268381638653254790146621996872217845824547180052200873341406465878510026471725014490889885207293288210781311 : Int) * 16678648433102336736622702755905956292917986933811971806179848434496158569405826965443995162348370121620129600260802637251049147234751806029305536565035073556971520 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G003082P08LogY * q11EdgeS003G003082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G003082P08LogY * q11EdgeS003G003082P08LogP6) / ((1 : Rat) - (q11EdgeS003G003082P08LogY ^ 2))))) + ((q11EdgeS003G003082P08LogK : Rat) * L2.lo)) = N3.frac (4773713989706582753248687740894087089270159271676388816268381638653254790146621996872217845824547180052200873341406465878510026471725014490889885207293288210781311) (16678648433102336736622702755905956292917986933811971806179848434496158569405826965443995162348370121620129600260802637251049147234751806029305536565035073556971520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (15543541012933280496064144949766597999608599195789150099846682478776416261286798932228894994670977902347599262227806385880367596853201167915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (101082717776377798403773956096399735108593860204921041249574838996946415572156527063296940377868909828000785456126076589400297862028798824420033554939606506405888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (16678648433102336736622702755905956292917986933811971806179848434496158569405826965443995162348370121620129600260802637251049147234751806029305536565035073556971520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((4448826863024864769004890402521930789128405023301599072788455439495867145227263603132879724069657888301912355148199999229636248357452332552 : Int) * 101082717776377798403773956096399735108593860204921041249574838996946415572156527063296940377868909828000785456126076589400297862028798824420033554939606506405888 + (1994637654327637552598609292535047059860954419845929500677806922415642740827610364881150393179853343923479420648250070689173814912406389504050657594541 : Int) * 15543541012933280496064144949766597999608599195789150099846682478776416261286798932228894994670977902347599262227806385880367596853201167915) * (16678648433102336736622702755905956292917986933811971806179848434496158569405826965443995162348370121620129600260802637251049147234751806029305536565035073556971520 : Int) = (4773713990364813179176808133251628155806724801430503774817538373876931074543784101345329266235326809801552476836154674692432549799152373411983993743630005216979841 : Int) * 15543541012933280496064144949766597999608599195789150099846682478776416261286798932228894994670977902347599262227806385880367596853201167915 * 101082717776377798403773956096399735108593860204921041249574838996946415572156527063296940377868909828000785456126076589400297862028798824420033554939606506405888 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G003082P08LogY * q11EdgeS003G003082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G003082P08LogY * q11EdgeS003G003082P08LogP6) / ((1 : Rat) - (q11EdgeS003G003082P08LogY ^ 2))))) = N3.frac (4773713990364813179176808133251628155806724801430503774817538373876931074543784101345329266235326809801552476836154674692432549799152373411983993743630005216979841) (16678648433102336736622702755905956292917986933811971806179848434496158569405826965443995162348370121620129600260802637251049147234751806029305536565035073556971520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (16678648433102336736622702755905956292917986933811971806179848434496158569405826965443995162348370121620129600260802637251049147234751806029305536565035073556971520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1463869368957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (16678648433102336736622702755905956292917986933811971806179848434496158569405826965443995162348370121620129600260802637251049147234751806029305536565035073556971520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((4773713990364813179176808133251628155806724801430503774817538373876931074543784101345329266235326809801552476836154674692432549799152373411983993743630005216979841 : Int) * 1463869368957 + (1 : Int) * 16678648433102336736622702755905956292917986933811971806179848434496158569405826965443995162348370121620129600260802637251049147234751806029305536565035073556971520) * (16678648433102336736622702755905956292917986933811971806179848434496158569405826965443995162348370121620129600260802637251049147234751806029305536565035073556971520 : Int) = (4773713990376206715230496991322768876323409789375719425692637902511039087063966018689467402519563750497160787342125297916817771180131767118128866111263742519651201 : Int) * 16678648433102336736622702755905956292917986933811971806179848434496158569405826965443995162348370121620129600260802637251049147234751806029305536565035073556971520 * 1463869368957 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G003082P08LogY * q11EdgeS003G003082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G003082P08LogY * q11EdgeS003G003082P08LogP6) / ((1 : Rat) - (q11EdgeS003G003082P08LogY ^ 2))))) + ((q11EdgeS003G003082P08LogUp - q11EdgeS003G003082P08LogDown) / q11EdgeS003G003082P08LogDown)) = N3.frac (4773713990376206715230496991322768876323409789375719425692637902511039087063966018689467402519563750497160787342125297916817771180131767118128866111263742519651201) (16678648433102336736622702755905956292917986933811971806179848434496158569405826965443995162348370121620129600260802637251049147234751806029305536565035073556971520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G003082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (16678648433102336736622702755905956292917986933811971806179848434496158569405826965443995162348370121620129600260802637251049147234751806029305536565035073556971520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (16678648433102336736622702755905956292917986933811971806179848434496158569405826965443995162348370121620129600260802637251049147234751806029305536565035073556971520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((4773713990376206715230496991322768876323409789375719425692637902511039087063966018689467402519563750497160787342125297916817771180131767118128866111263742519651201 : Int) * 1 + (0 : Int) * 16678648433102336736622702755905956292917986933811971806179848434496158569405826965443995162348370121620129600260802637251049147234751806029305536565035073556971520) * (16678648433102336736622702755905956292917986933811971806179848434496158569405826965443995162348370121620129600260802637251049147234751806029305536565035073556971520 : Int) = (4773713990376206715230496991322768876323409789375719425692637902511039087063966018689467402519563750497160787342125297916817771180131767118128866111263742519651201 : Int) * 16678648433102336736622702755905956292917986933811971806179848434496158569405826965443995162348370121620129600260802637251049147234751806029305536565035073556971520 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G003082P08LogY * q11EdgeS003G003082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G003082P08LogY * q11EdgeS003G003082P08LogP6) / ((1 : Rat) - (q11EdgeS003G003082P08LogY ^ 2))))) + ((q11EdgeS003G003082P08LogUp - q11EdgeS003G003082P08LogDown) / q11EdgeS003G003082P08LogDown)) + ((q11EdgeS003G003082P08LogK : Rat) * L2.hi)) = N3.frac (4773713990376206715230496991322768876323409789375719425692637902511039087063966018689467402519563750497160787342125297916817771180131767118128866111263742519651201) (16678648433102336736622702755905956292917986933811971806179848434496158569405826965443995162348370121620129600260802637251049147234751806029305536565035073556971520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (16678648433102336736622702755905956292917986933811971806179848434496158569405826965443995162348370121620129600260802637251049147234751806029305536565035073556971520 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (314699003364 : Int) * 16678648433102336736622702755905956292917986933811971806179848434496158569405826965443995162348370121620129600260802637251049147234751806029305536565035073556971520 ≤ (4773713989706582753248687740894087089270159271676388816268381638653254790146621996872217845824547180052200873341406465878510026471725014490889885207293288210781311 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3502514012223693546773206844304105163883118904264807120313675476059869809278078984354619793655684696348323061723973765304730818214027072981028889592302032237101056 rfl
  have hInt114 : (4773713989706582753248687740894087089270159271676388816268381638653254790146621996872217845824547180052200873341406465878510026471725014490889885207293288210781311 : Int) * 1099511627776 < ((314699003364 : Int)+1) * 16678648433102336736622702755905956292917986933811971806179848434496158569405826965443995162348370121620129600260802637251049147234751806029305536565035073556971520 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13176134420878643189849495911601851129034868029547164685866172958436288760127747981089375368692685425271806538536828871946318329020724733048276646972733041319870463 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G003082P08LogY * q11EdgeS003G003082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G003082P08LogY * q11EdgeS003G003082P08LogP6) / ((1 : Rat) - (q11EdgeS003G003082P08LogY ^ 2))))) + ((q11EdgeS003G003082P08LogK : Rat) * L2.lo))) = N3.frac (314699003364) 1099511627776 := root129_rdn_cert (314699003364 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (16678648433102336736622702755905956292917986933811971806179848434496158569405826965443995162348370121620129600260802637251049147234751806029305536565035073556971520 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((314699003409 : Int)-1) * 16678648433102336736622702755905956292917986933811971806179848434496158569405826965443995162348370121620129600260802637251049147234751806029305536565035073556971520 < (4773713990376206715230496991322768876323409789375719425692637902511039087063966018689467402519563750497160787342125297916817771180131767118128866111263742519651201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5901315392154304975748623065286107382997390730184138500836914030509517110288210181770900807558247003061956098785946099026327392570644057975519439286524624624418815 rfl
  have hInt118 : (4773713990376206715230496991322768876323409789375719425692637902511039087063966018689467402519563750497160787342125297916817771180131767118128866111263742519651201 : Int) * 1099511627776 ≤ (314699003409 : Int) * 16678648433102336736622702755905956292917986933811971806179848434496158569405826965443995162348370121620129600260802637251049147234751806029305536565035073556971520 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10777333040948031760874079690619848909920596203627833305342934403986641459117616783673094354790123118558173501474856538224721754664107748053786097278510448932552704 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G003082P08LogY * q11EdgeS003G003082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G003082P08LogY * q11EdgeS003G003082P08LogP6) / ((1 : Rat) - (q11EdgeS003G003082P08LogY ^ 2))))) + ((q11EdgeS003G003082P08LogUp - q11EdgeS003G003082P08LogDown) / q11EdgeS003G003082P08LogDown)) + ((q11EdgeS003G003082P08LogK : Rat) * L2.hi))) = N3.frac (314699003409) 1099511627776 := root129_rup_cert (314699003409 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G003082P08LogPositive.lo = N3.frac (78674750841) (274877906944) := rfl
  have hBridge121 : q11EdgeS003G003082P08LogPositive.hi = N3.frac (314699003409) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (314699003364 : Int) * 274877906944 = (78674750841 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G003082P08LogY * q11EdgeS003G003082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G003082P08LogY * q11EdgeS003G003082P08LogP6) / ((1 : Rat) - (q11EdgeS003G003082P08LogY ^ 2))))) + ((q11EdgeS003G003082P08LogK : Rat) * L2.lo))) = q11EdgeS003G003082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (314699003409 : Int) * 1099511627776 = (314699003409 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G003082P08LogY * q11EdgeS003G003082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G003082P08LogY * q11EdgeS003G003082P08LogP6) / ((1 : Rat) - (q11EdgeS003G003082P08LogY ^ 2))))) + ((q11EdgeS003G003082P08LogUp - q11EdgeS003G003082P08LogDown) / q11EdgeS003G003082P08LogDown)) + ((q11EdgeS003G003082P08LogK : Rat) * L2.hi))) = q11EdgeS003G003082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G003082P08LogValue : QI := ⟨((78674750841 : Rat) / 274877906944), ((314699003409 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G003082P08LogValue_exact : logI q11EdgeS003G003082P08LogArgument = q11EdgeS003G003082P08LogValue := by
  refine q11LogI082_exact q11EdgeS003G003082P08LogArgument q11EdgeS003G003082P08LogK q11EdgeS003G003082P08LogPositive q11EdgeS003G003082P08LogValue q11EdgeS003G003082P08LogK_exact q11EdgeS003G003082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082P08LogArgument = N3.frac (132375508806379229888706339654123725460961) (99427185411370758423280913475174025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (99427185411370758423280913475174025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99427185411370758423280913475174024999999 rfl
  have hInt7 : (0 : Int) * 99427185411370758423280913475174025000000 < (132375508806379229888706339654123725460961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132375508806379229888706339654123725460960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G003082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G003082P08LogPositive.lo = N3.frac (78674750841) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G003082P08LogPositive.hi = N3.frac (314699003409) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G003082P08LogValue.lo = N3.frac (78674750841) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G003082P08LogValue.hi = N3.frac (314699003409) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (78674750841 : Int) * 274877906944 = (78674750841 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G003082P08LogPositive.lo = q11EdgeS003G003082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (314699003409 : Int) * 1099511627776 = (314699003409 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G003082P08LogPositive.hi = q11EdgeS003G003082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G003082P08AtanMagnitude : Rat := ((357425363578808888719 : Rat) / 67989839512500000000)
def q11EdgeS003G003082P08AtanReduced : Rat := ((67989839512500000000 : Rat) / 357425363578808888719)
def q11EdgeS003G003082P08AtanRatio : Rat := ((-85466005528808888719 : Rat) / 1497691293827735554876)
def q11EdgeS003G003082P08AtanDown : Rat := ((-31371907965 : Rat) / 549755813888)
def q11EdgeS003G003082P08AtanUp : Rat := ((-62743815929 : Rat) / 1099511627776)
def q11EdgeS003G003082P08AtanIndex : Nat := 1
theorem q11EdgeS003G003082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G003082P08AtanArgument = q11EdgeS003G003082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS003G003082P08AtanArgument = N3.frac (357425363578808888719) (67989839512500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (67989839512500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67989839512499999999 rfl
  have hInt5 : (0 : Int) * 67989839512500000000 ≤ (357425363578808888719 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 357425363578808888719 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G003082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G003082P08AtanMagnitude = N3.frac (357425363578808888719) (67989839512500000000) := rfl
  have hInt8 : (67989839512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (67989839512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (357425363578808888719 : Int) * 67989839512500000000 = (357425363578808888719 : Int) * 67989839512500000000 := rfl
  have hBridge11 : q11EdgeS003G003082P08AtanArgument = q11EdgeS003G003082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G003082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS003G003082P08AtanMagnitude = q11EdgeS003G003082P08AtanReduced := by
  have hBridge1 : q11EdgeS003G003082P08AtanMagnitude = N3.frac (357425363578808888719) (67989839512500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (67989839512500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67989839512499999999 rfl
  have hInt5 : (1 : Int) * 67989839512500000000 < (357425363578808888719 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 289435524066308888718 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G003082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (67989839512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (357425363578808888719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (357425363578808888719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 67989839512500000000 * (357425363578808888719 : Int) = (67989839512500000000 : Int) * 1 * (357425363578808888719 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G003082P08AtanMagnitude) = N3.frac (67989839512500000000) (357425363578808888719) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G003082P08AtanReduced = N3.frac (67989839512500000000) (357425363578808888719) := rfl
  have hInt14 : (357425363578808888719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (357425363578808888719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (67989839512500000000 : Int) * 357425363578808888719 = (67989839512500000000 : Int) * 357425363578808888719 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G003082P08AtanMagnitude) = q11EdgeS003G003082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G003082P08AtanIndex_exact : atIdx q11EdgeS003G003082P08AtanReduced = q11EdgeS003G003082P08AtanIndex := by
  have hBridge1 : q11EdgeS003G003082P08AtanReduced = N3.frac (67989839512500000000) (357425363578808888719) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (357425363578808888719 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 357425363578808888718 rfl
  have hInt12 : (1 : Int) * 357425363578808888719 ≤ (67989839512500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 186493352521191111281 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G003082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (357425363578808888719 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 357425363578808888718 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (67989839512500000000 : Int) * 8 < (3 : Int) * 357425363578808888719 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 528357374636426666156 rfl
  have hBridge25 : q11EdgeS003G003082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G003082P08AtanIndex]
theorem q11EdgeS003G003082P08AtanRatio_exact : (q11EdgeS003G003082P08AtanReduced - (q11EdgeS003G003082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS003G003082P08AtanReduced * ((q11EdgeS003G003082P08AtanIndex : Rat) / 4)) = q11EdgeS003G003082P08AtanRatio := by
  have hBridge1 : q11EdgeS003G003082P08AtanReduced = N3.frac (67989839512500000000) (357425363578808888719) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G003082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G003082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G003082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G003082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (357425363578808888719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1429701454315235554876 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((67989839512500000000 : Int) * 4 - (1 : Int) * 357425363578808888719) * (1429701454315235554876 : Int) = (-85466005528808888719 : Int) * 357425363578808888719 * 4 := rfl
  have hBridge16 : (q11EdgeS003G003082P08AtanReduced - ((q11EdgeS003G003082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-85466005528808888719) (1429701454315235554876) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (357425363578808888719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (357425363578808888719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (67989839512500000000 : Int) * (1 : Int) * (357425363578808888719 : Int) = (16997459878125000000 : Int) * 357425363578808888719 * 4 := rfl
  have hBridge22 : (q11EdgeS003G003082P08AtanReduced * ((q11EdgeS003G003082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (16997459878125000000) (357425363578808888719) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (357425363578808888719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (357425363578808888719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 357425363578808888719 + (16997459878125000000 : Int) * 1) * (357425363578808888719 : Int) = (374422823456933888719 : Int) * 1 * 357425363578808888719 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G003082P08AtanReduced * ((q11EdgeS003G003082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (374422823456933888719) (357425363578808888719) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1429701454315235554876 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (357425363578808888719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1497691293827735554876 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (374422823456933888719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-85466005528808888719 : Int) * 357425363578808888719 * (1497691293827735554876 : Int) = (-85466005528808888719 : Int) * 1429701454315235554876 * (374422823456933888719 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G003082P08AtanReduced - ((q11EdgeS003G003082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G003082P08AtanReduced * ((q11EdgeS003G003082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-85466005528808888719) (1497691293827735554876) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G003082P08AtanRatio = N3.frac (-85466005528808888719) (1497691293827735554876) := rfl
  have hInt35 : (1497691293827735554876 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1497691293827735554876 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-85466005528808888719 : Int) * 1497691293827735554876 = (-85466005528808888719 : Int) * 1497691293827735554876 := rfl
  have hBridge38 : ((q11EdgeS003G003082P08AtanReduced - ((q11EdgeS003G003082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G003082P08AtanReduced * ((q11EdgeS003G003082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G003082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G003082P08AtanDown_exact : rdn q11EdgeS003G003082P08AtanRatio = q11EdgeS003G003082P08AtanDown := by
  have hBridge1 : q11EdgeS003G003082P08AtanRatio = N3.frac (-85466005528808888719) (1497691293827735554876) := rfl
  have hInt2 : 0 < (1497691293827735554876 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-62743815930 : Int) * 1497691293827735554876 ≤ (-85466005528808888719 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1397707886010824515736 rfl
  have hInt4 : (-85466005528808888719 : Int) * 1099511627776 < ((-62743815930 : Int)+1) * 1497691293827735554876 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99983407816911039139 rfl
  have hBridge5 : (rdn q11EdgeS003G003082P08AtanRatio) = N3.frac (-62743815930) 1099511627776 := root129_rdn_cert (-62743815930 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G003082P08AtanDown = N3.frac (-31371907965) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-62743815930 : Int) * 549755813888 = (-31371907965 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G003082P08AtanRatio) = q11EdgeS003G003082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G003082P08AtanUp_exact : rup q11EdgeS003G003082P08AtanRatio = q11EdgeS003G003082P08AtanUp := by
  have hBridge1 : q11EdgeS003G003082P08AtanRatio = N3.frac (-85466005528808888719) (1497691293827735554876) := rfl
  have hInt2 : 0 < (1497691293827735554876 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-62743815929 : Int)-1) * 1497691293827735554876 < (-85466005528808888719 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1397707886010824515735 rfl
  have hInt4 : (-85466005528808888719 : Int) * 1099511627776 ≤ (-62743815929 : Int) * 1497691293827735554876 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 99983407816911039140 rfl
  have hBridge5 : (rup q11EdgeS003G003082P08AtanRatio) = N3.frac (-62743815929) 1099511627776 := root129_rup_cert (-62743815929 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G003082P08AtanUp = N3.frac (-62743815929) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-62743815929 : Int) * 1099511627776 = (-62743815929 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G003082P08AtanRatio) = q11EdgeS003G003082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G003082P08AtanH0 : Rat := ((193962726820684063317276680124952463003413352541833272210673532015402275878586817984951134574609392455682715162464997473 : Rat) / (77 * 2 ^ 390))
def q11EdgeS003G003082P08AtanH1 : Rat := ((641212476693377203764523417762086075143066987157776825664041304266571150037173847922905867114037 : Rat) / (231 * 2 ^ 312))
def q11EdgeS003G003082P08AtanH2 : Rat := ((2120805847789876960340535925170522893629170037129906750327673276249598293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS003G003082P08AtanH3 : Rat := ((1002244261906503804355176802932767457085022268471 : Rat) / (77 * 2 ^ 156))
def q11EdgeS003G003082P08AtanH4 : Rat := ((3315688234455950356470959 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G003082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G003082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G003082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G003082P08AtanP1 : Rat := ((984196609364430441225 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G003082P08AtanP2 : Rat := ((968642965884441290072847158541448179500625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G003082P08AtanP3 : Rat := ((953335122708172786996041098115634586592985925886510768913265625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G003082P08AtanP4 : Rat := ((938269195357406892951411870868549049722447839905181548067454912032041030474375390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G003082P08AtanP5 : Rat := ((923441360741852263927931080641311230074333609379960691221053101408279221196376194919255685286750478515625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G003082P08AtanP6 : Rat := ((908847856189006865077410403819905133272282063825024791667242405189805899782008239576449223348701966221845696047554101806640625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G003082P08AtanH6_exact : hsum (-q11EdgeS003G003082P08AtanDown ^ 2) 6 0 = q11EdgeS003G003082P08AtanH6 := by
  have hBridge1 : q11EdgeS003G003082P08AtanDown = N3.frac (-31371907965) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31371907965 : Int) * (-31371907965 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (984196609364430441225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G003082P08AtanDown * q11EdgeS003G003082P08AtanDown) = N3.frac (984196609364430441225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P08AtanDown ^ 2) = (q11EdgeS003G003082P08AtanDown * q11EdgeS003G003082P08AtanDown) := pow_two q11EdgeS003G003082P08AtanDown
  have hBridge8 : (q11EdgeS003G003082P08AtanDown ^ 2) = N3.frac (984196609364430441225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082P08AtanDown ^ 2)) = N3.frac (-984196609364430441225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (984196609364430441225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G003082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G003082P08AtanH5_exact : hsum (-q11EdgeS003G003082P08AtanDown ^ 2) 5 1 = q11EdgeS003G003082P08AtanH5 := by
  have hBridge1 : q11EdgeS003G003082P08AtanDown = N3.frac (-31371907965) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31371907965 : Int) * (-31371907965 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (984196609364430441225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G003082P08AtanDown * q11EdgeS003G003082P08AtanDown) = N3.frac (984196609364430441225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P08AtanDown ^ 2) = (q11EdgeS003G003082P08AtanDown * q11EdgeS003G003082P08AtanDown) := pow_two q11EdgeS003G003082P08AtanDown
  have hBridge8 : (q11EdgeS003G003082P08AtanDown ^ 2) = N3.frac (984196609364430441225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082P08AtanDown ^ 2)) = N3.frac (-984196609364430441225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (984196609364430441225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-984196609364430441225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G003082P08AtanDown ^ 2)) * q11EdgeS003G003082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G003082P08AtanDown ^ 2)) * q11EdgeS003G003082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G003082P08AtanDown ^ 2)) * q11EdgeS003G003082P08AtanH6)) = q11EdgeS003G003082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082P08AtanDown ^ 2) 5 0 q11EdgeS003G003082P08AtanH6 q11EdgeS003G003082P08AtanH5 q11EdgeS003G003082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9e68f873352b0523 : q11EdgeS003G003082P08AtanH4 = N3.frac (3315688234455950356470959) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G003082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P08AtanH4_exact : hsum (-q11EdgeS003G003082P08AtanDown ^ 2) 4 2 = q11EdgeS003G003082P08AtanH4 := by
  have hBridge1 : q11EdgeS003G003082P08AtanDown = N3.frac (-31371907965) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31371907965 : Int) * (-31371907965 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (984196609364430441225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G003082P08AtanDown * q11EdgeS003G003082P08AtanDown) = N3.frac (984196609364430441225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P08AtanDown ^ 2) = (q11EdgeS003G003082P08AtanDown * q11EdgeS003G003082P08AtanDown) := pow_two q11EdgeS003G003082P08AtanDown
  have hBridge8 : (q11EdgeS003G003082P08AtanDown ^ 2) = N3.frac (984196609364430441225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082P08AtanDown ^ 2)) = N3.frac (-984196609364430441225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (984196609364430441225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082P08AtanH4 = N3.frac (3315688234455950356470959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9e68f873352b0523
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-984196609364430441225 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-984196609364430441225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G003082P08AtanDown ^ 2)) * q11EdgeS003G003082P08AtanH5) = N3.frac (-984196609364430441225) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-984196609364430441225 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3315688234455950356470959 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G003082P08AtanDown ^ 2)) * q11EdgeS003G003082P08AtanH5)) = N3.frac (3315688234455950356470959) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3315688234455950356470959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3315688234455950356470959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G003082P08AtanDown ^ 2)) * q11EdgeS003G003082P08AtanH5)) = q11EdgeS003G003082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082P08AtanDown ^ 2) 4 1 q11EdgeS003G003082P08AtanH5 q11EdgeS003G003082P08AtanH4 q11EdgeS003G003082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b901e1b88d15a178 : q11EdgeS003G003082P08AtanH3 = N3.frac (1002244261906503804355176802932767457085022268471) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G003082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P08AtanH3_exact : hsum (-q11EdgeS003G003082P08AtanDown ^ 2) 3 3 = q11EdgeS003G003082P08AtanH3 := by
  have hBridge1 : q11EdgeS003G003082P08AtanDown = N3.frac (-31371907965) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31371907965 : Int) * (-31371907965 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (984196609364430441225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G003082P08AtanDown * q11EdgeS003G003082P08AtanDown) = N3.frac (984196609364430441225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P08AtanDown ^ 2) = (q11EdgeS003G003082P08AtanDown * q11EdgeS003G003082P08AtanDown) := pow_two q11EdgeS003G003082P08AtanDown
  have hBridge8 : (q11EdgeS003G003082P08AtanDown ^ 2) = N3.frac (984196609364430441225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082P08AtanDown ^ 2)) = N3.frac (-984196609364430441225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (984196609364430441225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082P08AtanH3 = N3.frac (1002244261906503804355176802932767457085022268471) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b901e1b88d15a178
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082P08AtanH4 = N3.frac (3315688234455950356470959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9e68f873352b0523
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-984196609364430441225 : Int) * (3315688234455950356470959 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-362587679784564558550931365668159846918764975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G003082P08AtanDown ^ 2)) * q11EdgeS003G003082P08AtanH4) = N3.frac (-362587679784564558550931365668159846918764975) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-362587679784564558550931365668159846918764975 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1002244261906503804355176802932767457085022268471 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G003082P08AtanDown ^ 2)) * q11EdgeS003G003082P08AtanH4)) = N3.frac (1002244261906503804355176802932767457085022268471) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1002244261906503804355176802932767457085022268471 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1002244261906503804355176802932767457085022268471 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G003082P08AtanDown ^ 2)) * q11EdgeS003G003082P08AtanH4)) = q11EdgeS003G003082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082P08AtanDown ^ 2) 3 2 q11EdgeS003G003082P08AtanH4 q11EdgeS003G003082P08AtanH3 q11EdgeS003G003082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0fadd8fd183a1ca1 : q11EdgeS003G003082P08AtanH2 = N3.frac (2120805847789876960340535925170522893629170037129906750327673276249598293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G003082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P08AtanH2_exact : hsum (-q11EdgeS003G003082P08AtanDown ^ 2) 2 4 = q11EdgeS003G003082P08AtanH2 := by
  have hBridge1 : q11EdgeS003G003082P08AtanDown = N3.frac (-31371907965) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31371907965 : Int) * (-31371907965 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (984196609364430441225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G003082P08AtanDown * q11EdgeS003G003082P08AtanDown) = N3.frac (984196609364430441225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P08AtanDown ^ 2) = (q11EdgeS003G003082P08AtanDown * q11EdgeS003G003082P08AtanDown) := pow_two q11EdgeS003G003082P08AtanDown
  have hBridge8 : (q11EdgeS003G003082P08AtanDown ^ 2) = N3.frac (984196609364430441225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082P08AtanDown ^ 2)) = N3.frac (-984196609364430441225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (984196609364430441225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082P08AtanH2 = N3.frac (2120805847789876960340535925170522893629170037129906750327673276249598293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0fadd8fd183a1ca1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082P08AtanH3 = N3.frac (1002244261906503804355176802932767457085022268471) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b901e1b88d15a178
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-984196609364430441225 : Int) * (1002244261906503804355176802932767457085022268471 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-986405404323337237873776082160189145154305259714461732476836936116975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G003082P08AtanDown ^ 2)) * q11EdgeS003G003082P08AtanH3) = N3.frac (-986405404323337237873776082160189145154305259714461732476836936116975) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-986405404323337237873776082160189145154305259714461732476836936116975 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2120805847789876960340535925170522893629170037129906750327673276249598293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G003082P08AtanDown ^ 2)) * q11EdgeS003G003082P08AtanH3)) = N3.frac (2120805847789876960340535925170522893629170037129906750327673276249598293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2120805847789876960340535925170522893629170037129906750327673276249598293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2120805847789876960340535925170522893629170037129906750327673276249598293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G003082P08AtanDown ^ 2)) * q11EdgeS003G003082P08AtanH3)) = q11EdgeS003G003082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082P08AtanDown ^ 2) 2 3 q11EdgeS003G003082P08AtanH3 q11EdgeS003G003082P08AtanH2 q11EdgeS003G003082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2b081ba4bf8d0ff9 : q11EdgeS003G003082P08AtanH1 = N3.frac (641212476693377203764523417762086075143066987157776825664041304266571150037173847922905867114037) (((231 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G003082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P08AtanH1_exact : hsum (-q11EdgeS003G003082P08AtanDown ^ 2) 1 5 = q11EdgeS003G003082P08AtanH1 := by
  have hBridge1 : q11EdgeS003G003082P08AtanDown = N3.frac (-31371907965) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31371907965 : Int) * (-31371907965 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (984196609364430441225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G003082P08AtanDown * q11EdgeS003G003082P08AtanDown) = N3.frac (984196609364430441225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P08AtanDown ^ 2) = (q11EdgeS003G003082P08AtanDown * q11EdgeS003G003082P08AtanDown) := pow_two q11EdgeS003G003082P08AtanDown
  have hBridge8 : (q11EdgeS003G003082P08AtanDown ^ 2) = N3.frac (984196609364430441225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082P08AtanDown ^ 2)) = N3.frac (-984196609364430441225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (984196609364430441225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082P08AtanH1 = N3.frac (641212476693377203764523417762086075143066987157776825664041304266571150037173847922905867114037) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2b081ba4bf8d0ff9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082P08AtanH2 = N3.frac (2120805847789876960340535925170522893629170037129906750327673276249598293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0fadd8fd183a1ca1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-984196609364430441225 : Int) * (2120805847789876960340535925170522893629170037129906750327673276249598293 : Int) * (((77 * 2 ^ 312 : Nat) : Int) : Int) = (-417457984903010651951401598908173942425910819103380098864101445401958952594814171229399365785 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G003082P08AtanDown ^ 2)) * q11EdgeS003G003082P08AtanH2) = N3.frac (-417457984903010651951401598908173942425910819103380098864101445401958952594814171229399365785) (((77 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 312 : Nat) : Int) + (-417457984903010651951401598908173942425910819103380098864101445401958952594814171229399365785 : Int) * 3) * (((231 * 2 ^ 312 : Nat) : Int) : Int) = (641212476693377203764523417762086075143066987157776825664041304266571150037173847922905867114037 : Int) * 3 * ((77 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G003082P08AtanDown ^ 2)) * q11EdgeS003G003082P08AtanH2)) = N3.frac (641212476693377203764523417762086075143066987157776825664041304266571150037173847922905867114037) (((231 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (641212476693377203764523417762086075143066987157776825664041304266571150037173847922905867114037 : Int) * ((231 * 2 ^ 312 : Nat) : Int) = (641212476693377203764523417762086075143066987157776825664041304266571150037173847922905867114037 : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G003082P08AtanDown ^ 2)) * q11EdgeS003G003082P08AtanH2)) = q11EdgeS003G003082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082P08AtanDown ^ 2) 1 4 q11EdgeS003G003082P08AtanH2 q11EdgeS003G003082P08AtanH1 q11EdgeS003G003082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_639437d2635f172e : q11EdgeS003G003082P08AtanH0 = N3.frac (193962726820684063317276680124952463003413352541833272210673532015402275878586817984951134574609392455682715162464997473) (((77 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G003082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P08AtanH0_exact : hsum (-q11EdgeS003G003082P08AtanDown ^ 2) 0 6 = q11EdgeS003G003082P08AtanH0 := by
  have hBridge1 : q11EdgeS003G003082P08AtanDown = N3.frac (-31371907965) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31371907965 : Int) * (-31371907965 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (984196609364430441225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G003082P08AtanDown * q11EdgeS003G003082P08AtanDown) = N3.frac (984196609364430441225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P08AtanDown ^ 2) = (q11EdgeS003G003082P08AtanDown * q11EdgeS003G003082P08AtanDown) := pow_two q11EdgeS003G003082P08AtanDown
  have hBridge8 : (q11EdgeS003G003082P08AtanDown ^ 2) = N3.frac (984196609364430441225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082P08AtanDown ^ 2)) = N3.frac (-984196609364430441225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (984196609364430441225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082P08AtanH0 = N3.frac (193962726820684063317276680124952463003413352541833272210673532015402275878586817984951134574609392455682715162464997473) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_639437d2635f172e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082P08AtanH1 = N3.frac (641212476693377203764523417762086075143066987157776825664041304266571150037173847922905867114037) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2b081ba4bf8d0ff9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-984196609364430441225 : Int) * (641212476693377203764523417762086075143066987157776825664041304266571150037173847922905867114037 : Int) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (-210359715147930240834429488555265828019602583020448968975657880720641011351435908098369529463471822212347573766991775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G003082P08AtanDown ^ 2)) * q11EdgeS003G003082P08AtanH1) = N3.frac (-210359715147930240834429488555265828019602583020448968975657880720641011351435908098369529463471822212347573766991775) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 390 : Nat) : Int) + (-210359715147930240834429488555265828019602583020448968975657880720641011351435908098369529463471822212347573766991775 : Int) * 1) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (193962726820684063317276680124952463003413352541833272210673532015402275878586817984951134574609392455682715162464997473 : Int) * 1 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G003082P08AtanDown ^ 2)) * q11EdgeS003G003082P08AtanH1)) = N3.frac (193962726820684063317276680124952463003413352541833272210673532015402275878586817984951134574609392455682715162464997473) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (193962726820684063317276680124952463003413352541833272210673532015402275878586817984951134574609392455682715162464997473 : Int) * ((77 * 2 ^ 390 : Nat) : Int) = (193962726820684063317276680124952463003413352541833272210673532015402275878586817984951134574609392455682715162464997473 : Int) * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G003082P08AtanDown ^ 2)) * q11EdgeS003G003082P08AtanH1)) = q11EdgeS003G003082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082P08AtanDown ^ 2) 0 5 q11EdgeS003G003082P08AtanH1 q11EdgeS003G003082P08AtanH0 q11EdgeS003G003082P08AtanH1_exact hBridge33
theorem q11EdgeS003G003082P08AtanP0_exact : (q11EdgeS003G003082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G003082P08AtanP0 := by
  have hBridge1 : q11EdgeS003G003082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G003082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_cce9c7283e1dd0c3 : q11EdgeS003G003082P08AtanP1 = N3.frac (984196609364430441225) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G003082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P08AtanP1_exact : (q11EdgeS003G003082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G003082P08AtanP1 := by
  have hBridge1 : q11EdgeS003G003082P08AtanP1 = N3.frac (984196609364430441225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_cce9c7283e1dd0c3
  have hBridge2 : q11EdgeS003G003082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G003082P08AtanDown = N3.frac (-31371907965) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31371907965 : Int) * (-31371907965 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (984196609364430441225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G003082P08AtanDown * q11EdgeS003G003082P08AtanDown) = N3.frac (984196609364430441225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P08AtanDown ^ 2) = (q11EdgeS003G003082P08AtanDown * q11EdgeS003G003082P08AtanDown) := pow_two q11EdgeS003G003082P08AtanDown
  have hBridge10 : (q11EdgeS003G003082P08AtanDown ^ 2) = N3.frac (984196609364430441225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (984196609364430441225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (984196609364430441225 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082P08AtanP0 * (q11EdgeS003G003082P08AtanDown ^ 2)) = N3.frac (984196609364430441225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (984196609364430441225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (984196609364430441225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082P08AtanP0 * (q11EdgeS003G003082P08AtanDown ^ 2)) = q11EdgeS003G003082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P08AtanDown ^ 2) 0 q11EdgeS003G003082P08AtanP0 q11EdgeS003G003082P08AtanP1 q11EdgeS003G003082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_53bc51eb3c857101 : q11EdgeS003G003082P08AtanP2 = N3.frac (968642965884441290072847158541448179500625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G003082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P08AtanP2_exact : (q11EdgeS003G003082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G003082P08AtanP2 := by
  have hBridge1 : q11EdgeS003G003082P08AtanP2 = N3.frac (968642965884441290072847158541448179500625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_53bc51eb3c857101
  have hBridge2 : q11EdgeS003G003082P08AtanP1 = N3.frac (984196609364430441225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_cce9c7283e1dd0c3
  have hBridge3 : q11EdgeS003G003082P08AtanDown = N3.frac (-31371907965) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31371907965 : Int) * (-31371907965 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (984196609364430441225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G003082P08AtanDown * q11EdgeS003G003082P08AtanDown) = N3.frac (984196609364430441225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P08AtanDown ^ 2) = (q11EdgeS003G003082P08AtanDown * q11EdgeS003G003082P08AtanDown) := pow_two q11EdgeS003G003082P08AtanDown
  have hBridge10 : (q11EdgeS003G003082P08AtanDown ^ 2) = N3.frac (984196609364430441225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (984196609364430441225 : Int) * (984196609364430441225 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (968642965884441290072847158541448179500625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082P08AtanP1 * (q11EdgeS003G003082P08AtanDown ^ 2)) = N3.frac (968642965884441290072847158541448179500625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (968642965884441290072847158541448179500625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (968642965884441290072847158541448179500625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082P08AtanP1 * (q11EdgeS003G003082P08AtanDown ^ 2)) = q11EdgeS003G003082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P08AtanDown ^ 2) 1 q11EdgeS003G003082P08AtanP1 q11EdgeS003G003082P08AtanP2 q11EdgeS003G003082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2231d966358290e2 : q11EdgeS003G003082P08AtanP3 = N3.frac (953335122708172786996041098115634586592985925886510768913265625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G003082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P08AtanP3_exact : (q11EdgeS003G003082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G003082P08AtanP3 := by
  have hBridge1 : q11EdgeS003G003082P08AtanP3 = N3.frac (953335122708172786996041098115634586592985925886510768913265625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2231d966358290e2
  have hBridge2 : q11EdgeS003G003082P08AtanP2 = N3.frac (968642965884441290072847158541448179500625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_53bc51eb3c857101
  have hBridge3 : q11EdgeS003G003082P08AtanDown = N3.frac (-31371907965) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31371907965 : Int) * (-31371907965 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (984196609364430441225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G003082P08AtanDown * q11EdgeS003G003082P08AtanDown) = N3.frac (984196609364430441225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P08AtanDown ^ 2) = (q11EdgeS003G003082P08AtanDown * q11EdgeS003G003082P08AtanDown) := pow_two q11EdgeS003G003082P08AtanDown
  have hBridge10 : (q11EdgeS003G003082P08AtanDown ^ 2) = N3.frac (984196609364430441225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (968642965884441290072847158541448179500625 : Int) * (984196609364430441225 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (953335122708172786996041098115634586592985925886510768913265625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082P08AtanP2 * (q11EdgeS003G003082P08AtanDown ^ 2)) = N3.frac (953335122708172786996041098115634586592985925886510768913265625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (953335122708172786996041098115634586592985925886510768913265625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (953335122708172786996041098115634586592985925886510768913265625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082P08AtanP2 * (q11EdgeS003G003082P08AtanDown ^ 2)) = q11EdgeS003G003082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P08AtanDown ^ 2) 2 q11EdgeS003G003082P08AtanP2 q11EdgeS003G003082P08AtanP3 q11EdgeS003G003082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d42674c6ff2a314e : q11EdgeS003G003082P08AtanP4 = N3.frac (938269195357406892951411870868549049722447839905181548067454912032041030474375390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G003082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P08AtanP4_exact : (q11EdgeS003G003082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G003082P08AtanP4 := by
  have hBridge1 : q11EdgeS003G003082P08AtanP4 = N3.frac (938269195357406892951411870868549049722447839905181548067454912032041030474375390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d42674c6ff2a314e
  have hBridge2 : q11EdgeS003G003082P08AtanP3 = N3.frac (953335122708172786996041098115634586592985925886510768913265625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2231d966358290e2
  have hBridge3 : q11EdgeS003G003082P08AtanDown = N3.frac (-31371907965) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31371907965 : Int) * (-31371907965 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (984196609364430441225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G003082P08AtanDown * q11EdgeS003G003082P08AtanDown) = N3.frac (984196609364430441225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P08AtanDown ^ 2) = (q11EdgeS003G003082P08AtanDown * q11EdgeS003G003082P08AtanDown) := pow_two q11EdgeS003G003082P08AtanDown
  have hBridge10 : (q11EdgeS003G003082P08AtanDown ^ 2) = N3.frac (984196609364430441225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (953335122708172786996041098115634586592985925886510768913265625 : Int) * (984196609364430441225 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (938269195357406892951411870868549049722447839905181548067454912032041030474375390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082P08AtanP3 * (q11EdgeS003G003082P08AtanDown ^ 2)) = N3.frac (938269195357406892951411870868549049722447839905181548067454912032041030474375390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (938269195357406892951411870868549049722447839905181548067454912032041030474375390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (938269195357406892951411870868549049722447839905181548067454912032041030474375390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082P08AtanP3 * (q11EdgeS003G003082P08AtanDown ^ 2)) = q11EdgeS003G003082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P08AtanDown ^ 2) 3 q11EdgeS003G003082P08AtanP3 q11EdgeS003G003082P08AtanP4 q11EdgeS003G003082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d49950e716f849e0 : q11EdgeS003G003082P08AtanP5 = N3.frac (923441360741852263927931080641311230074333609379960691221053101408279221196376194919255685286750478515625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G003082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P08AtanP5_exact : (q11EdgeS003G003082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G003082P08AtanP5 := by
  have hBridge1 : q11EdgeS003G003082P08AtanP5 = N3.frac (923441360741852263927931080641311230074333609379960691221053101408279221196376194919255685286750478515625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d49950e716f849e0
  have hBridge2 : q11EdgeS003G003082P08AtanP4 = N3.frac (938269195357406892951411870868549049722447839905181548067454912032041030474375390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d42674c6ff2a314e
  have hBridge3 : q11EdgeS003G003082P08AtanDown = N3.frac (-31371907965) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31371907965 : Int) * (-31371907965 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (984196609364430441225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G003082P08AtanDown * q11EdgeS003G003082P08AtanDown) = N3.frac (984196609364430441225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P08AtanDown ^ 2) = (q11EdgeS003G003082P08AtanDown * q11EdgeS003G003082P08AtanDown) := pow_two q11EdgeS003G003082P08AtanDown
  have hBridge10 : (q11EdgeS003G003082P08AtanDown ^ 2) = N3.frac (984196609364430441225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (938269195357406892951411870868549049722447839905181548067454912032041030474375390625 : Int) * (984196609364430441225 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (923441360741852263927931080641311230074333609379960691221053101408279221196376194919255685286750478515625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082P08AtanP4 * (q11EdgeS003G003082P08AtanDown ^ 2)) = N3.frac (923441360741852263927931080641311230074333609379960691221053101408279221196376194919255685286750478515625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (923441360741852263927931080641311230074333609379960691221053101408279221196376194919255685286750478515625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (923441360741852263927931080641311230074333609379960691221053101408279221196376194919255685286750478515625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082P08AtanP4 * (q11EdgeS003G003082P08AtanDown ^ 2)) = q11EdgeS003G003082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P08AtanDown ^ 2) 4 q11EdgeS003G003082P08AtanP4 q11EdgeS003G003082P08AtanP5 q11EdgeS003G003082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a0e3351c7003d38d : q11EdgeS003G003082P08AtanP6 = N3.frac (908847856189006865077410403819905133272282063825024791667242405189805899782008239576449223348701966221845696047554101806640625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G003082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P08AtanP6_exact : (q11EdgeS003G003082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G003082P08AtanP6 := by
  have hBridge1 : q11EdgeS003G003082P08AtanP6 = N3.frac (908847856189006865077410403819905133272282063825024791667242405189805899782008239576449223348701966221845696047554101806640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a0e3351c7003d38d
  have hBridge2 : q11EdgeS003G003082P08AtanP5 = N3.frac (923441360741852263927931080641311230074333609379960691221053101408279221196376194919255685286750478515625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d49950e716f849e0
  have hBridge3 : q11EdgeS003G003082P08AtanDown = N3.frac (-31371907965) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31371907965 : Int) * (-31371907965 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (984196609364430441225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G003082P08AtanDown * q11EdgeS003G003082P08AtanDown) = N3.frac (984196609364430441225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P08AtanDown ^ 2) = (q11EdgeS003G003082P08AtanDown * q11EdgeS003G003082P08AtanDown) := pow_two q11EdgeS003G003082P08AtanDown
  have hBridge10 : (q11EdgeS003G003082P08AtanDown ^ 2) = N3.frac (984196609364430441225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (923441360741852263927931080641311230074333609379960691221053101408279221196376194919255685286750478515625 : Int) * (984196609364430441225 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (908847856189006865077410403819905133272282063825024791667242405189805899782008239576449223348701966221845696047554101806640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082P08AtanP5 * (q11EdgeS003G003082P08AtanDown ^ 2)) = N3.frac (908847856189006865077410403819905133272282063825024791667242405189805899782008239576449223348701966221845696047554101806640625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (908847856189006865077410403819905133272282063825024791667242405189805899782008239576449223348701966221845696047554101806640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (908847856189006865077410403819905133272282063825024791667242405189805899782008239576449223348701966221845696047554101806640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082P08AtanP5 * (q11EdgeS003G003082P08AtanDown ^ 2)) = q11EdgeS003G003082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P08AtanDown ^ 2) 5 q11EdgeS003G003082P08AtanP5 q11EdgeS003G003082P08AtanP6 q11EdgeS003G003082P08AtanP5_exact hBridge19
def q11EdgeS003G003082P08AtanSeries : QI := ⟨((-23907943859991962751130903969718125588998890657004413369092137221571876985280612572850255018558543190830978792371888647769035302195956322616017881852006665 : Rat) / (1001 * 2 ^ 507)), ((-23907943859610504466333465352582200926427779017157469733898195034576047473482788834939098647986163846119279578193000140732781193591984950037969445134282487 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS003G003082P08AtanShifted : QI := ⟨((37593503080032789913035475081736507890680718055159709973262273573650784241834948110578793268183146830816075602841648617016470080553316787468583091691930895353149702493283 : Rat) / (477313995361328125 * 2 ^ 507)), ((37593503080214683397931307429965419478211431889348741995521208553636327074443959784856098505335177597993593720249426118471353525688320547870588484725505278746567897820061 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS003G003082P08AtanPositive : QI := ⟨((276552723298644053173967681120726291363387863004476216743191116840686279726021286154388231297451922980981515139313468499722944644067160346865519533647635782227348656706659 : Rat) / (477313995361328125 * 2 ^ 507)), ((276552723298825946659863471964592421582474730063312595796507442777730266117673502985972735609982701071595969707654543749379743851778973076713394822250799789170077721209757 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS003G003082P08AtanValue : QI := ⟨((760213889593 : Rat) / 549755813888), ((380106944797 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_bd6ae874d914d7bb : q11EdgeS003G003082P08AtanSeries.lo = N3.frac (-23907943859991962751130903969718125588998890657004413369092137221571876985280612572850255018558543190830978792371888647769035302195956322616017881852006665) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G003082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1d0e55c5d1ba6733 : q11EdgeS003G003082P08AtanSeries.hi = N3.frac (-23907943859610504466333465352582200926427779017157469733898195034576047473482788834939098647986163846119279578193000140732781193591984950037969445134282487) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G003082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P08AtanSeries_exact : atser q11EdgeS003G003082P08AtanRatio = q11EdgeS003G003082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G003082P08AtanRatio q11EdgeS003G003082P08AtanDown q11EdgeS003G003082P08AtanUp q11EdgeS003G003082P08AtanH0 q11EdgeS003G003082P08AtanP6 q11EdgeS003G003082P08AtanSeries
    q11EdgeS003G003082P08AtanDown_exact q11EdgeS003G003082P08AtanUp_exact q11EdgeS003G003082P08AtanH0_exact q11EdgeS003G003082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082P08AtanDown = N3.frac (-31371907965) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G003082P08AtanUp = N3.frac (-62743815929) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G003082P08AtanH0 = N3.frac (193962726820684063317276680124952463003413352541833272210673532015402275878586817984951134574609392455682715162464997473) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_639437d2635f172e
  have hBridge7 : q11EdgeS003G003082P08AtanP6 = N3.frac (908847856189006865077410403819905133272282063825024791667242405189805899782008239576449223348701966221845696047554101806640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a0e3351c7003d38d
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-31371907965 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31371907964 rfl
  have hBridge11 : q11EdgeS003G003082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (-31371907965 : Int) * (193962726820684063317276680124952463003413352541833272210673532015402275878586817984951134574609392455682715162464997473 : Int) * (((77 * 2 ^ 429 : Nat) : Int) : Int) = (-6084980814458937492731836603320753369343151176794492228168042137048681161314565168086093748896975285944243481318161923256913572445 : Int) * 549755813888 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G003082P08AtanDown * q11EdgeS003G003082P08AtanH0) = N3.frac (-6084980814458937492731836603320753369343151176794492228168042137048681161314565168086093748896975285944243481318161923256913572445) (((77 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G003082P08AtanDown) = N3.frac (31371907965) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-31371907965) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (31371907965 : Int) * (908847856189006865077410403819905133272282063825024791667242405189805899782008239576449223348701966221845696047554101806640625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (28512291298549079015961691789171548276049092191838933628028027640959829044175176054864035616391207186526281948835231545236169913330078125 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G003082P08AtanDown) * q11EdgeS003G003082P08AtanP6) = N3.frac (28512291298549079015961691789171548276049092191838933628028027640959829044175176054864035616391207186526281948835231545236169913330078125) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (28512291298549079015961691789171548276049092191838933628028027640959829044175176054864035616391207186526281948835231545236169913330078125 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (28512291298549079015961691789171548276049092191838933628028027640959829044175176054864035616391207186526281948835231545236169913330078125 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G003082P08AtanDown) * q11EdgeS003G003082P08AtanP6) / (13 : Rat)) = N3.frac (28512291298549079015961691789171548276049092191838933628028027640959829044175176054864035616391207186526281948835231545236169913330078125) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt33 : ((-6084980814458937492731836603320753369343151176794492228168042137048681161314565168086093748896975285944243481318161923256913572445 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (28512291298549079015961691789171548276049092191838933628028027640959829044175176054864035616391207186526281948835231545236169913330078125 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (-23907943859991962751130903969718125588998890657004413369092137221571876985280612572850255018558543190830978792371888647769035302195956322616017881852006665 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G003082P08AtanDown * q11EdgeS003G003082P08AtanH0) - (((-q11EdgeS003G003082P08AtanDown) * q11EdgeS003G003082P08AtanP6) / (13 : Rat))) = N3.frac (-23907943859991962751130903969718125588998890657004413369092137221571876985280612572850255018558543190830978792371888647769035302195956322616017881852006665) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt38 : ((-6084980814458937492731836603320753369343151176794492228168042137048681161314565168086093748896975285944243481318161923256913572445 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (28512291298549079015961691789171548276049092191838933628028027640959829044175176054864035616391207186526281948835231545236169913330078125 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (-23907943859991958360238043993159957130898355124585978857531939678376098268964355865036582215581430741769493868125981922721615181570298356245851229019975415 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G003082P08AtanDown * q11EdgeS003G003082P08AtanH0) + (((-q11EdgeS003G003082P08AtanDown) * q11EdgeS003G003082P08AtanP6) / (13 : Rat))) = N3.frac (-23907943859991958360238043993159957130898355124585978857531939678376098268964355865036582215581430741769493868125981922721615181570298356245851229019975415) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-62743815929 : Int) * 549755813888 - (-31371907965 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS003G003082P08AtanUp - q11EdgeS003G003082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt48 : ((-23907943859991958360238043993159957130898355124585978857531939678376098268964355865036582215581430741769493868125981922721615181570298356245851229019975415 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 507 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (-23907943859610504466333465352582200926427779017157469733898195034576047473482788834939098647986163846119279578193000140732781193591984950037969445134282487 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G003082P08AtanDown * q11EdgeS003G003082P08AtanH0) + (((-q11EdgeS003G003082P08AtanDown) * q11EdgeS003G003082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G003082P08AtanUp - q11EdgeS003G003082P08AtanDown)) = N3.frac (-23907943859610504466333465352582200926427779017157469733898195034576047473482788834939098647986163846119279578193000140732781193591984950037969445134282487) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G003082P08AtanSeries.lo = N3.frac (-23907943859991962751130903969718125588998890657004413369092137221571876985280612572850255018558543190830978792371888647769035302195956322616017881852006665) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bd6ae874d914d7bb
  have hBridge53 : q11EdgeS003G003082P08AtanSeries.hi = N3.frac (-23907943859610504466333465352582200926427779017157469733898195034576047473482788834939098647986163846119279578193000140732781193591984950037969445134282487) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1d0e55c5d1ba6733
  have hInt54 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt56 : (-23907943859991962751130903969718125588998890657004413369092137221571876985280612572850255018558543190830978792371888647769035302195956322616017881852006665 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (-23907943859991962751130903969718125588998890657004413369092137221571876985280612572850255018558543190830978792371888647769035302195956322616017881852006665 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G003082P08AtanDown * q11EdgeS003G003082P08AtanH0) - (((-q11EdgeS003G003082P08AtanDown) * q11EdgeS003G003082P08AtanP6) / (13 : Rat))) = q11EdgeS003G003082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt60 : (-23907943859610504466333465352582200926427779017157469733898195034576047473482788834939098647986163846119279578193000140732781193591984950037969445134282487 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (-23907943859610504466333465352582200926427779017157469733898195034576047473482788834939098647986163846119279578193000140732781193591984950037969445134282487 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G003082P08AtanDown * q11EdgeS003G003082P08AtanH0) + (((-q11EdgeS003G003082P08AtanDown) * q11EdgeS003G003082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G003082P08AtanUp - q11EdgeS003G003082P08AtanDown)) = q11EdgeS003G003082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_4aa49fb35ca2021a : q11EdgeS003G003082P08AtanShifted.lo = N3.frac (37593503080032789913035475081736507890680718055159709973262273573650784241834948110578793268183146830816075602841648617016470080553316787468583091691930895353149702493283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G003082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3b33c366442dab0c : q11EdgeS003G003082P08AtanShifted.hi = N3.frac (37593503080214683397931307429965419478211431889348741995521208553636327074443959784856098505335177597993593720249426118471353525688320547870588484725505278746567897820061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G003082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P08AtanShifted_exact : atanS q11EdgeS003G003082P08AtanReduced = q11EdgeS003G003082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G003082P08AtanReduced q11EdgeS003G003082P08AtanRatio q11EdgeS003G003082P08AtanIndex q11EdgeS003G003082P08AtanSeries q11EdgeS003G003082P08AtanShifted
    q11EdgeS003G003082P08AtanIndex_exact q11EdgeS003G003082P08AtanRatio_exact q11EdgeS003G003082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G003082P08AtanSeries.lo = N3.frac (-23907943859991962751130903969718125588998890657004413369092137221571876985280612572850255018558543190830978792371888647769035302195956322616017881852006665) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bd6ae874d914d7bb
  have hBridge9 : q11EdgeS003G003082P08AtanSeries.hi = N3.frac (-23907943859610504466333465352582200926427779017157469733898195034576047473482788834939098647986163846119279578193000140732781193591984950037969445134282487) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1d0e55c5d1ba6733
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (-23907943859991962751130903969718125588998890657004413369092137221571876985280612572850255018558543190830978792371888647769035302195956322616017881852006665 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (37593503080032789913035475081736507890680718055159709973262273573650784241834948110578793268183146830816075602841648617016470080553316787468583091691930895353149702493283 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G003082P08AtanSeries.lo) = N3.frac (37593503080032789913035475081736507890680718055159709973262273573650784241834948110578793268183146830816075602841648617016470080553316787468583091691930895353149702493283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (-23907943859610504466333465352582200926427779017157469733898195034576047473482788834939098647986163846119279578193000140732781193591984950037969445134282487 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (37593503080214683397931307429965419478211431889348741995521208553636327074443959784856098505335177597993593720249426118471353525688320547870588484725505278746567897820061 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G003082P08AtanSeries.hi) = N3.frac (37593503080214683397931307429965419478211431889348741995521208553636327074443959784856098505335177597993593720249426118471353525688320547870588484725505278746567897820061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G003082P08AtanShifted.lo = N3.frac (37593503080032789913035475081736507890680718055159709973262273573650784241834948110578793268183146830816075602841648617016470080553316787468583091691930895353149702493283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4aa49fb35ca2021a
  have hBridge21 : q11EdgeS003G003082P08AtanShifted.hi = N3.frac (37593503080214683397931307429965419478211431889348741995521208553636327074443959784856098505335177597993593720249426118471353525688320547870588484725505278746567897820061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3b33c366442dab0c
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (37593503080032789913035475081736507890680718055159709973262273573650784241834948110578793268183146830816075602841648617016470080553316787468583091691930895353149702493283 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (37593503080032789913035475081736507890680718055159709973262273573650784241834948110578793268183146830816075602841648617016470080553316787468583091691930895353149702493283 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G003082P08AtanSeries.lo) = q11EdgeS003G003082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (37593503080214683397931307429965419478211431889348741995521208553636327074443959784856098505335177597993593720249426118471353525688320547870588484725505278746567897820061 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (37593503080214683397931307429965419478211431889348741995521208553636327074443959784856098505335177597993593720249426118471353525688320547870588484725505278746567897820061 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G003082P08AtanSeries.hi) = q11EdgeS003G003082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G003082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_1b2f47af5044428d : q11EdgeS003G003082P08AtanPositive.lo = N3.frac (276552723298644053173967681120726291363387863004476216743191116840686279726021286154388231297451922980981515139313468499722944644067160346865519533647635782227348656706659) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G003082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cba0e4bba136eaf3 : q11EdgeS003G003082P08AtanPositive.hi = N3.frac (276552723298825946659863471964592421582474730063312595796507442777730266117673502985972735609982701071595969707654543749379743851778973076713394822250799789170077721209757) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G003082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P08AtanPositive_exact : atanP q11EdgeS003G003082P08AtanMagnitude = q11EdgeS003G003082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G003082P08AtanMagnitude q11EdgeS003G003082P08AtanReduced q11EdgeS003G003082P08AtanShifted q11EdgeS003G003082P08AtanPositive
    q11EdgeS003G003082P08AtanReduced_exact q11EdgeS003G003082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082P08AtanMagnitude = N3.frac (357425363578808888719) (67989839512500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (67989839512500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67989839512499999999 rfl
  have hInt7 : (1 : Int) * 67989839512500000000 < (357425363578808888719 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 289435524066308888718 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G003082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G003082P08AtanShifted.lo = N3.frac (37593503080032789913035475081736507890680718055159709973262273573650784241834948110578793268183146830816075602841648617016470080553316787468583091691930895353149702493283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4aa49fb35ca2021a
  have hBridge24 : q11EdgeS003G003082P08AtanShifted.hi = N3.frac (37593503080214683397931307429965419478211431889348741995521208553636327074443959784856098505335177597993593720249426118471353525688320547870588484725505278746567897820061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3b33c366442dab0c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (37593503080214683397931307429965419478211431889348741995521208553636327074443959784856098505335177597993593720249426118471353525688320547870588484725505278746567897820061 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (276552723298644053173967681120726291363387863004476216743191116840686279726021286154388231297451922980981515139313468499722944644067160346865519533647635782227348656706659 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G003082P08AtanShifted.hi) = N3.frac (276552723298644053173967681120726291363387863004476216743191116840686279726021286154388231297451922980981515139313468499722944644067160346865519533647635782227348656706659) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (37593503080032789913035475081736507890680718055159709973262273573650784241834948110578793268183146830816075602841648617016470080553316787468583091691930895353149702493283 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (276552723298825946659863471964592421582474730063312595796507442777730266117673502985972735609982701071595969707654543749379743851778973076713394822250799789170077721209757 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G003082P08AtanShifted.lo) = N3.frac (276552723298825946659863471964592421582474730063312595796507442777730266117673502985972735609982701071595969707654543749379743851778973076713394822250799789170077721209757) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G003082P08AtanPositive.lo = N3.frac (276552723298644053173967681120726291363387863004476216743191116840686279726021286154388231297451922980981515139313468499722944644067160346865519533647635782227348656706659) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1b2f47af5044428d
  have hBridge46 : q11EdgeS003G003082P08AtanPositive.hi = N3.frac (276552723298825946659863471964592421582474730063312595796507442777730266117673502985972735609982701071595969707654543749379743851778973076713394822250799789170077721209757) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cba0e4bba136eaf3
  have hInt47 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (276552723298644053173967681120726291363387863004476216743191116840686279726021286154388231297451922980981515139313468499722944644067160346865519533647635782227348656706659 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (276552723298644053173967681120726291363387863004476216743191116840686279726021286154388231297451922980981515139313468499722944644067160346865519533647635782227348656706659 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G003082P08AtanShifted.hi) = q11EdgeS003G003082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (276552723298825946659863471964592421582474730063312595796507442777730266117673502985972735609982701071595969707654543749379743851778973076713394822250799789170077721209757 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (276552723298825946659863471964592421582474730063312595796507442777730266117673502985972735609982701071595969707654543749379743851778973076713394822250799789170077721209757 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G003082P08AtanShifted.lo) = q11EdgeS003G003082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G003082P08AtanValue_exact : atanI q11EdgeS003G003082P08AtanArgument = q11EdgeS003G003082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G003082P08AtanArgument q11EdgeS003G003082P08AtanMagnitude q11EdgeS003G003082P08AtanPositive q11EdgeS003G003082P08AtanValue
    q11EdgeS003G003082P08AtanMagnitude_exact q11EdgeS003G003082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082P08AtanArgument = N3.frac (357425363578808888719) (67989839512500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (67989839512500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67989839512499999999 rfl
  have hInt7 : (0 : Int) * 67989839512500000000 ≤ (357425363578808888719 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 357425363578808888719 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G003082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G003082P08AtanPositive.lo = N3.frac (276552723298644053173967681120726291363387863004476216743191116840686279726021286154388231297451922980981515139313468499722944644067160346865519533647635782227348656706659) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1b2f47af5044428d
  have hBridge10 : q11EdgeS003G003082P08AtanPositive.hi = N3.frac (276552723298825946659863471964592421582474730063312595796507442777730266117673502985972735609982701071595969707654543749379743851778973076713394822250799789170077721209757) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cba0e4bba136eaf3
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1520427779186 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (276552723298644053173967681120726291363387863004476216743191116840686279726021286154388231297451922980981515139313468499722944644067160346865519533647635782227348656706659 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3884298358699056726187696870339151748048708426993372573083856887050684463908076133641814333686479932277129021016598461246043954409805312116689715671172440225656428560384 rfl
  have hInt13 : (276552723298644053173967681120726291363387863004476216743191116840686279726021286154388231297451922980981515139313468499722944644067160346865519533647635782227348656706659 : Int) * 1099511627776 < ((1520427779186 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 196107400768744669585042948059130254463429482984695339235557174574389130611841388553745475852973069708106023494345195427927935159508119397745484119592827559774343571439615 rfl
  have hBridge14 : (rdn q11EdgeS003G003082P08AtanPositive.lo) = N3.frac (1520427779186) 1099511627776 := root129_rdn_cert (1520427779186 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1520427779188 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (276552723298825946659863471964592421582474730063312595796507442777730266117673502985972735609982701071595969707654543749379743851778973076713394822250799789170077721209757 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3886601990387218661042554163054449741871214372888082839444800623132455962542197415062176658363100762989060217907686789274411739207380029365154457901771359772639003410431 rfl
  have hInt17 : (276552723298825946659863471964592421582474730063312595796507442777730266117673502985972735609982701071595969707654543749379743851778973076713394822250799789170077721209757 : Int) * 1099511627776 ≤ (1520427779188 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 196105097137056507650188090766414956469606977038800628969196230838307359113207267272325113528296448877394092297454107099899567374710544680497019377362228640227360996589568 rfl
  have hBridge18 : (rup q11EdgeS003G003082P08AtanPositive.hi) = N3.frac (1520427779188) 1099511627776 := root129_rup_cert (1520427779188 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G003082P08AtanValue.lo = N3.frac (760213889593) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G003082P08AtanValue.hi = N3.frac (380106944797) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1520427779186 : Int) * 549755813888 = (760213889593 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G003082P08AtanPositive.lo) = q11EdgeS003G003082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1520427779188 : Int) * 274877906944 = (380106944797 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G003082P08AtanPositive.hi) = q11EdgeS003G003082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G003082P08 : EV := ⟨⟨((-370066016905 : Rat) / 549755813888), ((-740132033783 : Rat) / 1099511627776)⟩, ⟨((78674750841 : Rat) / 549755813888), ((314699003409 : Rat) / 2199023255552)⟩, ⟨((760213889593 : Rat) / 549755813888), ((380106944797 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G003082P08AtU_exact : edge q11EdgeS003G003082P08U q11EdgeS003G003082Y = q11EdgeS003G003082P08 := by
  refine q11Edge082_exact q11EdgeS003G003082P08U q11EdgeS003G003082Y q11EdgeS003G003082P08LogArgument q11EdgeS003G003082P08AtanArgument q11EdgeS003G003082P08LogValue q11EdgeS003G003082P08AtanValue q11EdgeS003G003082P08
    q11EdgeS003G003082P08LogArgument_exact q11EdgeS003G003082P08AtanArgument_exact q11EdgeS003G003082P08LogValue_exact q11EdgeS003G003082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082P08U = N3.frac (357425363578808888719) (315320765905721405000) := rfl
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
  have hInt18 : (0 : Int) * 315320765905721405000 ≤ (357425363578808888719 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 357425363578808888719 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G003082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (63064153181144281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63064153181144280 rfl
  have hInt22 : (0 : Int) * 63064153181144281 ≤ (13597967902500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13597967902500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G003082P08LogValue.lo = N3.frac (78674750841) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G003082P08LogValue.hi = N3.frac (314699003409) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (78674750841 : Int) * (549755813888 : Int) = (78674750841 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P08LogValue.lo) = N3.frac (78674750841) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (314699003409 : Int) * (2199023255552 : Int) = (314699003409 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P08LogValue.hi) = N3.frac (314699003409) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G003082P08AtanValue.lo = N3.frac (760213889593) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G003082P08AtanValue.hi = N3.frac (380106944797) (274877906944) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((78674750841 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-471081063047 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P08LogValue.lo) - (1 : Rat)) = N3.frac (-471081063047) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (173349424296287392481557872640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (357425363578808888719 : Int) * (-471081063047 : Int) * (173349424296287392481557872640000 : Int) = (-168376320234665767659799246066793 : Int) * 315320765905721405000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G003082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P08LogValue.lo) - (1 : Rat))) = N3.frac (-168376320234665767659799246066793) (173349424296287392481557872640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (63064153181144281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1083433901851796203009736704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (13597967902500000 : Int) * (760213889593 : Int) * (1083433901851796203009736704 : Int) = (323042627178759149646328125 : Int) * 63064153181144281 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G003082Y * q11EdgeS003G003082P08AtanValue.lo) = N3.frac (323042627178759149646328125) (1083433901851796203009736704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (173349424296287392481557872640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1083433901851796203009736704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (173349424296287392481557872640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-168376320234665767659799246066793 : Int) * 1083433901851796203009736704 + (323042627178759149646328125 : Int) * 173349424296287392481557872640000) * (173349424296287392481557872640000 : Int) = (-116689499886064303716386746066793 : Int) * 173349424296287392481557872640000 * 1083433901851796203009736704 := rfl
  have hBridge57 : ((q11EdgeS003G003082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082P08AtanValue.lo)) = N3.frac (-116689499886064303716386746066793) (173349424296287392481557872640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((314699003409 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1884324252143 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1884324252143) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (693397697185149569926231490560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (357425363578808888719 : Int) * (-1884324252143 : Int) * (693397697185149569926231490560000 : Int) = (-673505280922578929278150584274817 : Int) * 315320765905721405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G003082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P08LogValue.hi) - (1 : Rat))) = N3.frac (-673505280922578929278150584274817) (693397697185149569926231490560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (63064153181144281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (541716950925898101504868352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (13597967902500000 : Int) * (380106944797 : Int) * (541716950925898101504868352 : Int) = (161521313589592043071640625 : Int) * 63064153181144281 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G003082Y * q11EdgeS003G003082P08AtanValue.hi) = N3.frac (161521313589592043071640625) (541716950925898101504868352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (693397697185149569926231490560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (541716950925898101504868352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (693397697185149569926231490560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-673505280922578929278150584274817 : Int) * 541716950925898101504868352 + (161521313589592043071640625 : Int) * 693397697185149569926231490560000) * (693397697185149569926231490560000 : Int) = (-466757999527901114146450584274817 : Int) * 693397697185149569926231490560000 * 541716950925898101504868352 := rfl
  have hBridge77 : ((q11EdgeS003G003082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082P08AtanValue.hi)) = N3.frac (-466757999527901114146450584274817) (693397697185149569926231490560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (173349424296287392481557872640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-740132033810 : Int) * 173349424296287392481557872640000 ≤ (-116689499886064303716386746066793 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 109886712224693781208616908357632 rfl
  have hInt80 : (-116689499886064303716386746066793 : Int) * 1099511627776 < ((-740132033810 : Int)+1) * 173349424296287392481557872640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63462712071593611272940964282367 rfl
  have hBridge81 : (rdn ((q11EdgeS003G003082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082P08AtanValue.lo))) = N3.frac (-740132033810) 1099511627776 := root129_rdn_cert (-740132033810 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (693397697185149569926231490560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-740132033783 : Int)-1) * 693397697185149569926231490560000 < (-466757999527901114146450584274817 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 394929647806773190208288884523007 rfl
  have hInt84 : (-466757999527901114146450584274817 : Int) * 1099511627776 ≤ (-740132033783 : Int) * 693397697185149569926231490560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 298468049378376379717942606036992 rfl
  have hBridge85 : (rup ((q11EdgeS003G003082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082P08AtanValue.hi))) = N3.frac (-740132033783) 1099511627776 := root129_rup_cert (-740132033783 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G003082P08.g.lo = N3.frac (-370066016905) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-740132033810 : Int) * 549755813888 = (-370066016905 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G003082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082P08AtanValue.lo))) = q11EdgeS003G003082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G003082P08.g.hi = N3.frac (-740132033783) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-740132033783 : Int) * 1099511627776 = (-740132033783 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G003082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082P08AtanValue.hi))) = q11EdgeS003G003082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G003082P08.l.lo = N3.frac (78674750841) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (78674750841 : Int) * 549755813888 = (78674750841 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P08LogValue.lo) = q11EdgeS003G003082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G003082P08.l.hi = N3.frac (314699003409) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (314699003409 : Int) * 2199023255552 = (314699003409 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P08LogValue.hi) = q11EdgeS003G003082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G003082P08.a.lo = N3.frac (760213889593) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (760213889593 : Int) * 549755813888 = (760213889593 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G003082P08AtanValue.lo = q11EdgeS003G003082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G003082P08.a.hi = N3.frac (380106944797) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (380106944797 : Int) * 274877906944 = (380106944797 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G003082P08AtanValue.hi = q11EdgeS003G003082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G003082P08_exact : edge (q11EdgeS003G003082X - pinnedEdge 8) q11EdgeS003G003082Y = q11EdgeS003G003082P08 := by
  rw [q11EdgeS003G003082P08U_exact]
  exact q11EdgeS003G003082P08AtU_exact

end Li2Lean.P0.Q11Data
end
