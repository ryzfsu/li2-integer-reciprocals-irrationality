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
def q11EdgeS003G003082P03U : Rat := ((138625210567471191711 : Rat) / 78830191476430351250)
def q11EdgeS003G003082P03LogArgument : Rat := ((19505862647184195701652337666902515107521 : Rat) / 6214199088210672401455057092198376562500)
def q11EdgeS003G003082P03AtanArgument : Rat := ((46208403522490397237 : Rat) / 5665819959375000000)
theorem q11EdgeS003G003082P03U_exact : q11EdgeS003G003082X - pinnedEdge 3 = q11EdgeS003G003082P03U := by
  have hBridge1 : q11EdgeS003G003082X = N3.frac (751576320960960644969) (315320765905721405000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78830191476430351250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751576320960960644969 : Int) * 32 - (20 : Int) * 315320765905721405000) * (78830191476430351250 : Int) = (138625210567471191711 : Int) * 315320765905721405000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G003082X - pinnedEdge 3) = N3.frac (138625210567471191711) (78830191476430351250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G003082P03U = N3.frac (138625210567471191711) (78830191476430351250) := rfl
  have hInt9 : (78830191476430351250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78830191476430351250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (138625210567471191711 : Int) * 78830191476430351250 = (138625210567471191711 : Int) * 78830191476430351250 := rfl
  have hBridge12 : (q11EdgeS003G003082X - pinnedEdge 3) = q11EdgeS003G003082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G003082P03LogArgument_exact : q11EdgeS003G003082P03U ^ 2 + q11EdgeS003G003082Y ^ 2 = q11EdgeS003G003082P03LogArgument := by
  have hBridge1 : q11EdgeS003G003082P03U = N3.frac (138625210567471191711) (78830191476430351250) := rfl
  have hInt2 : (78830191476430351250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78830191476430351250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6214199088210672401455057092198376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (138625210567471191711 : Int) * (138625210567471191711 : Int) * (6214199088210672401455057092198376562500 : Int) = (19216949004875726561798822041902515107521 : Int) * 78830191476430351250 * 78830191476430351250 := rfl
  have hBridge6 : (q11EdgeS003G003082P03U * q11EdgeS003G003082P03U) = N3.frac (19216949004875726561798822041902515107521) (6214199088210672401455057092198376562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P03U ^ 2) = (q11EdgeS003G003082P03U * q11EdgeS003G003082P03U) := pow_two q11EdgeS003G003082P03U
  have hBridge8 : (q11EdgeS003G003082P03U ^ 2) = N3.frac (19216949004875726561798822041902515107521) (6214199088210672401455057092198376562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082Y = N3.frac (13597967902500000) (63064153181144281) := rfl
  have hInt10 : (63064153181144281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (63064153181144281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3977087416454830336931236539006961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13597967902500000 : Int) * (13597967902500000 : Int) * (3977087416454830336931236539006961 : Int) = (184904731077420249506250000000000 : Int) * 63064153181144281 * 63064153181144281 := rfl
  have hBridge14 : (q11EdgeS003G003082Y * q11EdgeS003G003082Y) = N3.frac (184904731077420249506250000000000) (3977087416454830336931236539006961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G003082Y ^ 2) = (q11EdgeS003G003082Y * q11EdgeS003G003082Y) := pow_two q11EdgeS003G003082Y
  have hBridge16 : (q11EdgeS003G003082Y ^ 2) = N3.frac (184904731077420249506250000000000) (3977087416454830336931236539006961) := hBridge15.trans hBridge14
  have hInt17 : (6214199088210672401455057092198376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3977087416454830336931236539006961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6214199088210672401455057092198376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((19216949004875726561798822041902515107521 : Int) * 3977087416454830336931236539006961 + (184904731077420249506250000000000 : Int) * 6214199088210672401455057092198376562500) * (6214199088210672401455057092198376562500 : Int) = (19505862647184195701652337666902515107521 : Int) * 6214199088210672401455057092198376562500 * 3977087416454830336931236539006961 := rfl
  have hBridge21 : ((q11EdgeS003G003082P03U ^ 2) + (q11EdgeS003G003082Y ^ 2)) = N3.frac (19505862647184195701652337666902515107521) (6214199088210672401455057092198376562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G003082P03LogArgument = N3.frac (19505862647184195701652337666902515107521) (6214199088210672401455057092198376562500) := rfl
  have hInt23 : (6214199088210672401455057092198376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6214199088210672401455057092198376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19505862647184195701652337666902515107521 : Int) * 6214199088210672401455057092198376562500 = (19505862647184195701652337666902515107521 : Int) * 6214199088210672401455057092198376562500 := rfl
  have hBridge26 : ((q11EdgeS003G003082P03U ^ 2) + (q11EdgeS003G003082Y ^ 2)) = q11EdgeS003G003082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G003082P03AtanArgument_exact : q11EdgeS003G003082P03U / q11EdgeS003G003082Y = q11EdgeS003G003082P03AtanArgument := by
  have hBridge1 : q11EdgeS003G003082P03U = N3.frac (138625210567471191711) (78830191476430351250) := rfl
  have hBridge2 : q11EdgeS003G003082Y = N3.frac (13597967902500000) (63064153181144281) := rfl
  have hInt3 : (78830191476430351250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (63064153181144281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5665819959375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13597967902500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (138625210567471191711 : Int) * 63064153181144281 * (5665819959375000000 : Int) = (46208403522490397237 : Int) * 78830191476430351250 * (13597967902500000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G003082P03U / q11EdgeS003G003082Y) = N3.frac (46208403522490397237) (5665819959375000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G003082P03AtanArgument = N3.frac (46208403522490397237) (5665819959375000000) := rfl
  have hInt10 : (5665819959375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5665819959375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (46208403522490397237 : Int) * 5665819959375000000 = (46208403522490397237 : Int) * 5665819959375000000 := rfl
  have hBridge13 : (q11EdgeS003G003082P03U / q11EdgeS003G003082Y) = q11EdgeS003G003082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G003082P03LogK : Int := 2
def q11EdgeS003G003082P03LogDown : Rat := ((862819266245 : Rat) / 1099511627776)
def q11EdgeS003G003082P03LogUp : Rat := ((431409633123 : Rat) / 549755813888)
def q11EdgeS003G003082P03LogY : Rat := ((-236692361531 : Rat) / 1962330894021)
theorem q11EdgeS003G003082P03LogK_exact : logRed q11EdgeS003G003082P03LogArgument = q11EdgeS003G003082P03LogK := by
  have hBridge1 : q11EdgeS003G003082P03LogArgument = N3.frac (19505862647184195701652337666902515107521) (6214199088210672401455057092198376562500) := rfl
  have hInt2 : (6214199088210672401455057092198376562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2938453049974345751090676554835540519881 : Int) * 19505862647184195701652337666902515107521 + (-9223563772962903692819585708831368783490 : Int) * 6214199088210672401455057092198376562500 = 1 := rfl
  have hBridge4 : q11EdgeS003G003082P03LogArgument.num = (19505862647184195701652337666902515107521 : Int) ∧ q11EdgeS003G003082P03LogArgument.den = (6214199088210672401455057092198376562500 : Nat) := N3.canonical hInt2 (2938453049974345751090676554835540519881) (-9223563772962903692819585708831368783490) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 19505862647184195701652337666902515107521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (19505862647184195701652337666902515107521 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 19505862647184195701652337666902515107521 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6214199088210672401455057092198376562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6214199088210672401455057092198376562500 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6214199088210672401455057092198376562500 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6214199088210672401455057092198376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12428398176421344802910114184396753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19505862647184195701652337666902515107521 : Int) * 1 * (12428398176421344802910114184396753125000 : Int) = (19505862647184195701652337666902515107521 : Int) * 6214199088210672401455057092198376562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G003082P03LogArgument / pow2z (1 : Int)) = N3.frac (19505862647184195701652337666902515107521) (12428398176421344802910114184396753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (12428398176421344802910114184396753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12428398176421344802910114184396753124999 rfl
  have hInt41 : (4 : Int) * 12428398176421344802910114184396753125000 < (19505862647184195701652337666902515107521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8803995235867207893316556263120532822562 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G003082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (133 : Int) - 132 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G003082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G003082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 19505862647184195701652337666902515107521 : Int) - (Nat.log2 6214199088210672401455057092198376562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G003082P03LogArgument (1) he hBridge42
theorem q11EdgeS003G003082P03LogDown_exact : rdn (q11EdgeS003G003082P03LogArgument / pow2z q11EdgeS003G003082P03LogK) = q11EdgeS003G003082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G003082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G003082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G003082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P03LogArgument = N3.frac (19505862647184195701652337666902515107521) (6214199088210672401455057092198376562500) := rfl
  have hInt10 : (6214199088210672401455057092198376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24856796352842689605820228368793506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19505862647184195701652337666902515107521 : Int) * 1 * (24856796352842689605820228368793506250000 : Int) = (19505862647184195701652337666902515107521 : Int) * 6214199088210672401455057092198376562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082P03LogArgument / pow2z q11EdgeS003G003082P03LogK) = N3.frac (19505862647184195701652337666902515107521) (24856796352842689605820228368793506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24856796352842689605820228368793506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (862819266245 : Int) * 24856796352842689605820228368793506250000 ≤ (19505862647184195701652337666902515107521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19449833219006518430836147233024838853296 rfl
  have hInt18 : (19505862647184195701652337666902515107521 : Int) * 1099511627776 < ((862819266245 : Int)+1) * 24856796352842689605820228368793506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5406963133836171174984081135768667396703 rfl
  have hBridge19 : (rdn (q11EdgeS003G003082P03LogArgument / pow2z q11EdgeS003G003082P03LogK)) = N3.frac (862819266245) 1099511627776 := root129_rdn_cert (862819266245 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G003082P03LogDown = N3.frac (862819266245) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (862819266245 : Int) * 1099511627776 = (862819266245 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G003082P03LogArgument / pow2z q11EdgeS003G003082P03LogK)) = q11EdgeS003G003082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G003082P03LogUp_exact : rup (q11EdgeS003G003082P03LogArgument / pow2z q11EdgeS003G003082P03LogK) = q11EdgeS003G003082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G003082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G003082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G003082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P03LogArgument = N3.frac (19505862647184195701652337666902515107521) (6214199088210672401455057092198376562500) := rfl
  have hInt10 : (6214199088210672401455057092198376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24856796352842689605820228368793506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19505862647184195701652337666902515107521 : Int) * 1 * (24856796352842689605820228368793506250000 : Int) = (19505862647184195701652337666902515107521 : Int) * 6214199088210672401455057092198376562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082P03LogArgument / pow2z q11EdgeS003G003082P03LogK) = N3.frac (19505862647184195701652337666902515107521) (24856796352842689605820228368793506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24856796352842689605820228368793506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((862819266246 : Int)-1) * 24856796352842689605820228368793506250000 < (19505862647184195701652337666902515107521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19449833219006518430836147233024838853295 rfl
  have hInt18 : (19505862647184195701652337666902515107521 : Int) * 1099511627776 ≤ (862819266246 : Int) * 24856796352842689605820228368793506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5406963133836171174984081135768667396704 rfl
  have hBridge19 : (rup (q11EdgeS003G003082P03LogArgument / pow2z q11EdgeS003G003082P03LogK)) = N3.frac (862819266246) 1099511627776 := root129_rup_cert (862819266246 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G003082P03LogUp = N3.frac (431409633123) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (862819266246 : Int) * 549755813888 = (431409633123 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G003082P03LogArgument / pow2z q11EdgeS003G003082P03LogK)) = q11EdgeS003G003082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G003082P03LogY_exact : logCoordinate q11EdgeS003G003082P03LogDown = q11EdgeS003G003082P03LogY := by
  have hBridge1 : q11EdgeS003G003082P03LogDown = N3.frac (862819266245) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((862819266245 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-236692361531 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G003082P03LogDown - (1 : Rat)) = N3.frac (-236692361531) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((862819266245 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1962330894021 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G003082P03LogDown + (1 : Rat)) = N3.frac (1962330894021) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1962330894021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1962330894021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-236692361531 : Int) * 1099511627776 * (1962330894021 : Int) = (-236692361531 : Int) * 1099511627776 * (1962330894021 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G003082P03LogDown - (1 : Rat)) / (q11EdgeS003G003082P03LogDown + (1 : Rat))) = N3.frac (-236692361531) (1962330894021) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G003082P03LogDown = ((q11EdgeS003G003082P03LogDown - (1 : Rat)) / (q11EdgeS003G003082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G003082P03LogDown = N3.frac (-236692361531) (1962330894021) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G003082P03LogY = N3.frac (-236692361531) (1962330894021) := rfl
  have hInt23 : (1962330894021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1962330894021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-236692361531 : Int) * 1962330894021 = (-236692361531 : Int) * 1962330894021 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G003082P03LogDown = q11EdgeS003G003082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G003082P03LogH0 : Rat := ((109189637439924859628682210184541175917499297876681613372228329791124481605219296249377527416943342062674215763904614055515364 : Rat) / 108658045073573642885895962476870083715016660177904118921225304755490991132168427955269570757573271512148060644736912506835795)
def q11EdgeS003G003082P03LogH1 : Rat := ((9488777222902777597489705614399430112824598088435564717594059909108291132560617642598571008461932729 : Rat) / 28217426642205455212678205405479304021224206604983606190669981974259717422148403371397183095765057995)
def q11EdgeS003G003082P03LogH2 : Rat := ((1480962040117095402785787704902183516597199711865058688437059859372723445024 : Rat) / 7327788437286112973224243383608089241208255806042051576062525911621853032195)
def q11EdgeS003G003082P03LogH3 : Rat := ((54992689852130477267043569521730097983057638303597 : Rat) / 380590931005090210305600893978175019137742400615679)
def q11EdgeS003G003082P03LogH4 : Rat := ((1587495458517997146185500 : Rat) / 14119389304640609489677617)
def q11EdgeS003G003082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G003082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G003082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G003082P03LogP1 : Rat := ((56023274007121608663961 : Rat) / 3850742537629257133548441)
def q11EdgeS003G003082P03LogP2 : Rat := ((3138607230477027667054439366590604379420209521 : Rat) / 14828218091107410791127307557591234511860093530481)
def q11EdgeS003G003082P03LogP3 : Rat := ((175835052873747604142307468955565873647617556286570027850651501772681 : Rat) / 57099650160671010180968130261881214866557837449678323969318383726923530121)
def q11EdgeS003G003082P03LogP4 : Rat := ((9850855347202677869681747794291183767714176768555270593201367854811138179576760959539049441 : Rat) / 219876051757445105553336665497241330035513298220651476810415443955270525367390156140757270876091361)
def q11EdgeS003G003082P03LogP5 : Rat := ((551877168320854692614981985000656317580573074684198597170692653430310237744629325665796494846196588267927933895801 : Rat) / 846686065508366048461526980339247405571558390996655472113443933159670060770143594456646005903168349445309563465482435118201)
def q11EdgeS003G003082P03LogP6 : Rat := ((30917965819113615581910974152003058247220070219608440610079804736508077296433300436056419384866032664855850960055461532891506485397927761 : Rat) / 3260370048471016918774607310788415987636001202021983297020775333469990219810633836584463115327425547839060074481271533077905257496847329576394274641)
theorem q11EdgeS003G003082P03LogH6_exact : hsum (q11EdgeS003G003082P03LogY ^ 2) 6 0 = q11EdgeS003G003082P03LogH6 := by
  have hBridge1 : q11EdgeS003G003082P03LogY = N3.frac (-236692361531) (1962330894021) := rfl
  have hInt2 : (1962330894021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1962330894021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3850742537629257133548441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-236692361531 : Int) * (-236692361531 : Int) * (3850742537629257133548441 : Int) = (56023274007121608663961 : Int) * 1962330894021 * 1962330894021 := rfl
  have hBridge6 : (q11EdgeS003G003082P03LogY * q11EdgeS003G003082P03LogY) = N3.frac (56023274007121608663961) (3850742537629257133548441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P03LogY ^ 2) = (q11EdgeS003G003082P03LogY * q11EdgeS003G003082P03LogY) := pow_two q11EdgeS003G003082P03LogY
  have hBridge8 : (q11EdgeS003G003082P03LogY ^ 2) = N3.frac (56023274007121608663961) (3850742537629257133548441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G003082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G003082P03LogH5_exact : hsum (q11EdgeS003G003082P03LogY ^ 2) 5 1 = q11EdgeS003G003082P03LogH5 := by
  have hBridge1 : q11EdgeS003G003082P03LogY = N3.frac (-236692361531) (1962330894021) := rfl
  have hInt2 : (1962330894021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1962330894021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3850742537629257133548441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-236692361531 : Int) * (-236692361531 : Int) * (3850742537629257133548441 : Int) = (56023274007121608663961 : Int) * 1962330894021 * 1962330894021 := rfl
  have hBridge6 : (q11EdgeS003G003082P03LogY * q11EdgeS003G003082P03LogY) = N3.frac (56023274007121608663961) (3850742537629257133548441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P03LogY ^ 2) = (q11EdgeS003G003082P03LogY * q11EdgeS003G003082P03LogY) := pow_two q11EdgeS003G003082P03LogY
  have hBridge8 : (q11EdgeS003G003082P03LogY ^ 2) = N3.frac (56023274007121608663961) (3850742537629257133548441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3850742537629257133548441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (56023274007121608663961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3850742537629257133548441 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G003082P03LogY ^ 2) * q11EdgeS003G003082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G003082P03LogY ^ 2) * q11EdgeS003G003082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G003082P03LogY ^ 2) * q11EdgeS003G003082P03LogH6)) = q11EdgeS003G003082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082P03LogY ^ 2) 5 0 q11EdgeS003G003082P03LogH6 q11EdgeS003G003082P03LogH5 q11EdgeS003G003082P03LogH6_exact hBridge32
theorem q11EdgeS003G003082P03LogH4_exact : hsum (q11EdgeS003G003082P03LogY ^ 2) 4 2 = q11EdgeS003G003082P03LogH4 := by
  have hBridge1 : q11EdgeS003G003082P03LogY = N3.frac (-236692361531) (1962330894021) := rfl
  have hInt2 : (1962330894021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1962330894021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3850742537629257133548441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-236692361531 : Int) * (-236692361531 : Int) * (3850742537629257133548441 : Int) = (56023274007121608663961 : Int) * 1962330894021 * 1962330894021 := rfl
  have hBridge6 : (q11EdgeS003G003082P03LogY * q11EdgeS003G003082P03LogY) = N3.frac (56023274007121608663961) (3850742537629257133548441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P03LogY ^ 2) = (q11EdgeS003G003082P03LogY * q11EdgeS003G003082P03LogY) := pow_two q11EdgeS003G003082P03LogY
  have hBridge8 : (q11EdgeS003G003082P03LogY ^ 2) = N3.frac (56023274007121608663961) (3850742537629257133548441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P03LogH4 = N3.frac (1587495458517997146185500) (14119389304640609489677617) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3850742537629257133548441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42358167913921828469032851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (56023274007121608663961 : Int) * (1 : Int) * (42358167913921828469032851 : Int) = (56023274007121608663961 : Int) * 3850742537629257133548441 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G003082P03LogY ^ 2) * q11EdgeS003G003082P03LogH5) = N3.frac (56023274007121608663961) (42358167913921828469032851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42358167913921828469032851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14119389304640609489677617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42358167913921828469032851 + (56023274007121608663961 : Int) * 9) * (14119389304640609489677617 : Int) = (1587495458517997146185500 : Int) * 9 * 42358167913921828469032851 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G003082P03LogY ^ 2) * q11EdgeS003G003082P03LogH5)) = N3.frac (1587495458517997146185500) (14119389304640609489677617) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14119389304640609489677617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14119389304640609489677617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1587495458517997146185500 : Int) * 14119389304640609489677617 = (1587495458517997146185500 : Int) * 14119389304640609489677617 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G003082P03LogY ^ 2) * q11EdgeS003G003082P03LogH5)) = q11EdgeS003G003082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082P03LogY ^ 2) 4 1 q11EdgeS003G003082P03LogH5 q11EdgeS003G003082P03LogH4 q11EdgeS003G003082P03LogH5_exact hBridge32
theorem q11EdgeS003G003082P03LogH3_exact : hsum (q11EdgeS003G003082P03LogY ^ 2) 3 3 = q11EdgeS003G003082P03LogH3 := by
  have hBridge1 : q11EdgeS003G003082P03LogY = N3.frac (-236692361531) (1962330894021) := rfl
  have hInt2 : (1962330894021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1962330894021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3850742537629257133548441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-236692361531 : Int) * (-236692361531 : Int) * (3850742537629257133548441 : Int) = (56023274007121608663961 : Int) * 1962330894021 * 1962330894021 := rfl
  have hBridge6 : (q11EdgeS003G003082P03LogY * q11EdgeS003G003082P03LogY) = N3.frac (56023274007121608663961) (3850742537629257133548441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P03LogY ^ 2) = (q11EdgeS003G003082P03LogY * q11EdgeS003G003082P03LogY) := pow_two q11EdgeS003G003082P03LogY
  have hBridge8 : (q11EdgeS003G003082P03LogY ^ 2) = N3.frac (56023274007121608663961) (3850742537629257133548441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P03LogH3 = N3.frac (54992689852130477267043569521730097983057638303597) (380590931005090210305600893978175019137742400615679) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082P03LogH4 = N3.frac (1587495458517997146185500) (14119389304640609489677617) := rfl
  have hInt19 : (3850742537629257133548441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14119389304640609489677617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54370133000727172900800127711167859876820342945097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (56023274007121608663961 : Int) * (1587495458517997146185500 : Int) * (54370133000727172900800127711167859876820342945097 : Int) = (88936693057614909463348830080319729462470765500 : Int) * 3850742537629257133548441 * 14119389304640609489677617 := rfl
  have hBridge23 : ((q11EdgeS003G003082P03LogY ^ 2) * q11EdgeS003G003082P03LogH4) = N3.frac (88936693057614909463348830080319729462470765500) (54370133000727172900800127711167859876820342945097) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54370133000727172900800127711167859876820342945097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (380590931005090210305600893978175019137742400615679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54370133000727172900800127711167859876820342945097 + (88936693057614909463348830080319729462470765500 : Int) * 7) * (380590931005090210305600893978175019137742400615679 : Int) = (54992689852130477267043569521730097983057638303597 : Int) * 7 * 54370133000727172900800127711167859876820342945097 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G003082P03LogY ^ 2) * q11EdgeS003G003082P03LogH4)) = N3.frac (54992689852130477267043569521730097983057638303597) (380590931005090210305600893978175019137742400615679) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (380590931005090210305600893978175019137742400615679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (380590931005090210305600893978175019137742400615679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54992689852130477267043569521730097983057638303597 : Int) * 380590931005090210305600893978175019137742400615679 = (54992689852130477267043569521730097983057638303597 : Int) * 380590931005090210305600893978175019137742400615679 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G003082P03LogY ^ 2) * q11EdgeS003G003082P03LogH4)) = q11EdgeS003G003082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082P03LogY ^ 2) 3 2 q11EdgeS003G003082P03LogH4 q11EdgeS003G003082P03LogH3 q11EdgeS003G003082P03LogH4_exact hBridge32
theorem q11EdgeS003G003082P03LogH2_exact : hsum (q11EdgeS003G003082P03LogY ^ 2) 2 4 = q11EdgeS003G003082P03LogH2 := by
  have hBridge1 : q11EdgeS003G003082P03LogY = N3.frac (-236692361531) (1962330894021) := rfl
  have hInt2 : (1962330894021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1962330894021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3850742537629257133548441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-236692361531 : Int) * (-236692361531 : Int) * (3850742537629257133548441 : Int) = (56023274007121608663961 : Int) * 1962330894021 * 1962330894021 := rfl
  have hBridge6 : (q11EdgeS003G003082P03LogY * q11EdgeS003G003082P03LogY) = N3.frac (56023274007121608663961) (3850742537629257133548441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P03LogY ^ 2) = (q11EdgeS003G003082P03LogY * q11EdgeS003G003082P03LogY) := pow_two q11EdgeS003G003082P03LogY
  have hBridge8 : (q11EdgeS003G003082P03LogY ^ 2) = N3.frac (56023274007121608663961) (3850742537629257133548441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P03LogH2 = N3.frac (1480962040117095402785787704902183516597199711865058688437059859372723445024) (7327788437286112973224243383608089241208255806042051576062525911621853032195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082P03LogH3 = N3.frac (54992689852130477267043569521730097983057638303597) (380590931005090210305600893978175019137742400615679) := rfl
  have hInt19 : (3850742537629257133548441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (380590931005090210305600893978175019137742400615679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1465557687457222594644848676721617848241651161208410315212505182324370606439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (56023274007121608663961 : Int) * (54992689852130477267043569521730097983057638303597 : Int) * (1465557687457222594644848676721617848241651161208410315212505182324370606439 : Int) = (3080870531974561628187805636113133671109710131329674644910935409670567717 : Int) * 3850742537629257133548441 * 380590931005090210305600893978175019137742400615679 := rfl
  have hBridge23 : ((q11EdgeS003G003082P03LogY ^ 2) * q11EdgeS003G003082P03LogH3) = N3.frac (3080870531974561628187805636113133671109710131329674644910935409670567717) (1465557687457222594644848676721617848241651161208410315212505182324370606439) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1465557687457222594644848676721617848241651161208410315212505182324370606439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7327788437286112973224243383608089241208255806042051576062525911621853032195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1465557687457222594644848676721617848241651161208410315212505182324370606439 + (3080870531974561628187805636113133671109710131329674644910935409670567717 : Int) * 5) * (7327788437286112973224243383608089241208255806042051576062525911621853032195 : Int) = (1480962040117095402785787704902183516597199711865058688437059859372723445024 : Int) * 5 * 1465557687457222594644848676721617848241651161208410315212505182324370606439 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G003082P03LogY ^ 2) * q11EdgeS003G003082P03LogH3)) = N3.frac (1480962040117095402785787704902183516597199711865058688437059859372723445024) (7327788437286112973224243383608089241208255806042051576062525911621853032195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7327788437286112973224243383608089241208255806042051576062525911621853032195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7327788437286112973224243383608089241208255806042051576062525911621853032195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1480962040117095402785787704902183516597199711865058688437059859372723445024 : Int) * 7327788437286112973224243383608089241208255806042051576062525911621853032195 = (1480962040117095402785787704902183516597199711865058688437059859372723445024 : Int) * 7327788437286112973224243383608089241208255806042051576062525911621853032195 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G003082P03LogY ^ 2) * q11EdgeS003G003082P03LogH3)) = q11EdgeS003G003082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082P03LogY ^ 2) 2 3 q11EdgeS003G003082P03LogH3 q11EdgeS003G003082P03LogH2 q11EdgeS003G003082P03LogH3_exact hBridge32
theorem q11EdgeS003G003082P03LogH1_exact : hsum (q11EdgeS003G003082P03LogY ^ 2) 1 5 = q11EdgeS003G003082P03LogH1 := by
  have hBridge1 : q11EdgeS003G003082P03LogY = N3.frac (-236692361531) (1962330894021) := rfl
  have hInt2 : (1962330894021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1962330894021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3850742537629257133548441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-236692361531 : Int) * (-236692361531 : Int) * (3850742537629257133548441 : Int) = (56023274007121608663961 : Int) * 1962330894021 * 1962330894021 := rfl
  have hBridge6 : (q11EdgeS003G003082P03LogY * q11EdgeS003G003082P03LogY) = N3.frac (56023274007121608663961) (3850742537629257133548441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P03LogY ^ 2) = (q11EdgeS003G003082P03LogY * q11EdgeS003G003082P03LogY) := pow_two q11EdgeS003G003082P03LogY
  have hBridge8 : (q11EdgeS003G003082P03LogY ^ 2) = N3.frac (56023274007121608663961) (3850742537629257133548441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P03LogH1 = N3.frac (9488777222902777597489705614399430112824598088435564717594059909108291132560617642598571008461932729) (28217426642205455212678205405479304021224206604983606190669981974259717422148403371397183095765057995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082P03LogH2 = N3.frac (1480962040117095402785787704902183516597199711865058688437059859372723445024) (7327788437286112973224243383608089241208255806042051576062525911621853032195) := rfl
  have hInt19 : (3850742537629257133548441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7327788437286112973224243383608089241208255806042051576062525911621853032195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (28217426642205455212678205405479304021224206604983606190669981974259717422148403371397183095765057995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (56023274007121608663961 : Int) * (1480962040117095402785787704902183516597199711865058688437059859372723445024 : Int) * (28217426642205455212678205405479304021224206604983606190669981974259717422148403371397183095765057995 : Int) = (82968342167625859930303812572995439083195886774362654037399251021718658511149852132843309873580064 : Int) * 3850742537629257133548441 * 7327788437286112973224243383608089241208255806042051576062525911621853032195 := rfl
  have hBridge23 : ((q11EdgeS003G003082P03LogY ^ 2) * q11EdgeS003G003082P03LogH2) = N3.frac (82968342167625859930303812572995439083195886774362654037399251021718658511149852132843309873580064) (28217426642205455212678205405479304021224206604983606190669981974259717422148403371397183095765057995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28217426642205455212678205405479304021224206604983606190669981974259717422148403371397183095765057995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (28217426642205455212678205405479304021224206604983606190669981974259717422148403371397183095765057995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 28217426642205455212678205405479304021224206604983606190669981974259717422148403371397183095765057995 + (82968342167625859930303812572995439083195886774362654037399251021718658511149852132843309873580064 : Int) * 3) * (28217426642205455212678205405479304021224206604983606190669981974259717422148403371397183095765057995 : Int) = (9488777222902777597489705614399430112824598088435564717594059909108291132560617642598571008461932729 : Int) * 3 * 28217426642205455212678205405479304021224206604983606190669981974259717422148403371397183095765057995 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G003082P03LogY ^ 2) * q11EdgeS003G003082P03LogH2)) = N3.frac (9488777222902777597489705614399430112824598088435564717594059909108291132560617642598571008461932729) (28217426642205455212678205405479304021224206604983606190669981974259717422148403371397183095765057995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (28217426642205455212678205405479304021224206604983606190669981974259717422148403371397183095765057995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28217426642205455212678205405479304021224206604983606190669981974259717422148403371397183095765057995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9488777222902777597489705614399430112824598088435564717594059909108291132560617642598571008461932729 : Int) * 28217426642205455212678205405479304021224206604983606190669981974259717422148403371397183095765057995 = (9488777222902777597489705614399430112824598088435564717594059909108291132560617642598571008461932729 : Int) * 28217426642205455212678205405479304021224206604983606190669981974259717422148403371397183095765057995 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G003082P03LogY ^ 2) * q11EdgeS003G003082P03LogH2)) = q11EdgeS003G003082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082P03LogY ^ 2) 1 4 q11EdgeS003G003082P03LogH2 q11EdgeS003G003082P03LogH1 q11EdgeS003G003082P03LogH2_exact hBridge32
theorem q11EdgeS003G003082P03LogH0_exact : hsum (q11EdgeS003G003082P03LogY ^ 2) 0 6 = q11EdgeS003G003082P03LogH0 := by
  have hBridge1 : q11EdgeS003G003082P03LogY = N3.frac (-236692361531) (1962330894021) := rfl
  have hInt2 : (1962330894021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1962330894021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3850742537629257133548441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-236692361531 : Int) * (-236692361531 : Int) * (3850742537629257133548441 : Int) = (56023274007121608663961 : Int) * 1962330894021 * 1962330894021 := rfl
  have hBridge6 : (q11EdgeS003G003082P03LogY * q11EdgeS003G003082P03LogY) = N3.frac (56023274007121608663961) (3850742537629257133548441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P03LogY ^ 2) = (q11EdgeS003G003082P03LogY * q11EdgeS003G003082P03LogY) := pow_two q11EdgeS003G003082P03LogY
  have hBridge8 : (q11EdgeS003G003082P03LogY ^ 2) = N3.frac (56023274007121608663961) (3850742537629257133548441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P03LogH0 = N3.frac (109189637439924859628682210184541175917499297876681613372228329791124481605219296249377527416943342062674215763904614055515364) (108658045073573642885895962476870083715016660177904118921225304755490991132168427955269570757573271512148060644736912506835795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082P03LogH1 = N3.frac (9488777222902777597489705614399430112824598088435564717594059909108291132560617642598571008461932729) (28217426642205455212678205405479304021224206604983606190669981974259717422148403371397183095765057995) := rfl
  have hInt19 : (3850742537629257133548441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (28217426642205455212678205405479304021224206604983606190669981974259717422148403371397183095765057995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (108658045073573642885895962476870083715016660177904118921225304755490991132168427955269570757573271512148060644736912506835795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (56023274007121608663961 : Int) * (9488777222902777597489705614399430112824598088435564717594059909108291132560617642598571008461932729 : Int) * (108658045073573642885895962476870083715016660177904118921225304755490991132168427955269570757573271512148060644736912506835795 : Int) = (531592366351216742786247707671092202482637698777494451003025035633490473050868294107956659370070550526155119167701548679569 : Int) * 3850742537629257133548441 * 28217426642205455212678205405479304021224206604983606190669981974259717422148403371397183095765057995 := rfl
  have hBridge23 : ((q11EdgeS003G003082P03LogY ^ 2) * q11EdgeS003G003082P03LogH1) = N3.frac (531592366351216742786247707671092202482637698777494451003025035633490473050868294107956659370070550526155119167701548679569) (108658045073573642885895962476870083715016660177904118921225304755490991132168427955269570757573271512148060644736912506835795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (108658045073573642885895962476870083715016660177904118921225304755490991132168427955269570757573271512148060644736912506835795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (108658045073573642885895962476870083715016660177904118921225304755490991132168427955269570757573271512148060644736912506835795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 108658045073573642885895962476870083715016660177904118921225304755490991132168427955269570757573271512148060644736912506835795 + (531592366351216742786247707671092202482637698777494451003025035633490473050868294107956659370070550526155119167701548679569 : Int) * 1) * (108658045073573642885895962476870083715016660177904118921225304755490991132168427955269570757573271512148060644736912506835795 : Int) = (109189637439924859628682210184541175917499297876681613372228329791124481605219296249377527416943342062674215763904614055515364 : Int) * 1 * 108658045073573642885895962476870083715016660177904118921225304755490991132168427955269570757573271512148060644736912506835795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G003082P03LogY ^ 2) * q11EdgeS003G003082P03LogH1)) = N3.frac (109189637439924859628682210184541175917499297876681613372228329791124481605219296249377527416943342062674215763904614055515364) (108658045073573642885895962476870083715016660177904118921225304755490991132168427955269570757573271512148060644736912506835795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (108658045073573642885895962476870083715016660177904118921225304755490991132168427955269570757573271512148060644736912506835795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (108658045073573642885895962476870083715016660177904118921225304755490991132168427955269570757573271512148060644736912506835795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (109189637439924859628682210184541175917499297876681613372228329791124481605219296249377527416943342062674215763904614055515364 : Int) * 108658045073573642885895962476870083715016660177904118921225304755490991132168427955269570757573271512148060644736912506835795 = (109189637439924859628682210184541175917499297876681613372228329791124481605219296249377527416943342062674215763904614055515364 : Int) * 108658045073573642885895962476870083715016660177904118921225304755490991132168427955269570757573271512148060644736912506835795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G003082P03LogY ^ 2) * q11EdgeS003G003082P03LogH1)) = q11EdgeS003G003082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082P03LogY ^ 2) 0 5 q11EdgeS003G003082P03LogH1 q11EdgeS003G003082P03LogH0 q11EdgeS003G003082P03LogH1_exact hBridge32
theorem q11EdgeS003G003082P03LogP0_exact : (q11EdgeS003G003082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G003082P03LogP0 := by
  have hBridge1 : q11EdgeS003G003082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G003082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G003082P03LogP1_exact : (q11EdgeS003G003082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G003082P03LogP1 := by
  have hBridge1 : q11EdgeS003G003082P03LogP1 = N3.frac (56023274007121608663961) (3850742537629257133548441) := rfl
  have hBridge2 : q11EdgeS003G003082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G003082P03LogY = N3.frac (-236692361531) (1962330894021) := rfl
  have hInt4 : (1962330894021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1962330894021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3850742537629257133548441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-236692361531 : Int) * (-236692361531 : Int) * (3850742537629257133548441 : Int) = (56023274007121608663961 : Int) * 1962330894021 * 1962330894021 := rfl
  have hBridge8 : (q11EdgeS003G003082P03LogY * q11EdgeS003G003082P03LogY) = N3.frac (56023274007121608663961) (3850742537629257133548441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P03LogY ^ 2) = (q11EdgeS003G003082P03LogY * q11EdgeS003G003082P03LogY) := pow_two q11EdgeS003G003082P03LogY
  have hBridge10 : (q11EdgeS003G003082P03LogY ^ 2) = N3.frac (56023274007121608663961) (3850742537629257133548441) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3850742537629257133548441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3850742537629257133548441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (56023274007121608663961 : Int) * (3850742537629257133548441 : Int) = (56023274007121608663961 : Int) * 1 * 3850742537629257133548441 := rfl
  have hBridge15 : (q11EdgeS003G003082P03LogP0 * (q11EdgeS003G003082P03LogY ^ 2)) = N3.frac (56023274007121608663961) (3850742537629257133548441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3850742537629257133548441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3850742537629257133548441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (56023274007121608663961 : Int) * 3850742537629257133548441 = (56023274007121608663961 : Int) * 3850742537629257133548441 := rfl
  have hBridge19 : (q11EdgeS003G003082P03LogP0 * (q11EdgeS003G003082P03LogY ^ 2)) = q11EdgeS003G003082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P03LogY ^ 2) 0 q11EdgeS003G003082P03LogP0 q11EdgeS003G003082P03LogP1 q11EdgeS003G003082P03LogP0_exact hBridge19
theorem q11EdgeS003G003082P03LogP2_exact : (q11EdgeS003G003082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G003082P03LogP2 := by
  have hBridge1 : q11EdgeS003G003082P03LogP2 = N3.frac (3138607230477027667054439366590604379420209521) (14828218091107410791127307557591234511860093530481) := rfl
  have hBridge2 : q11EdgeS003G003082P03LogP1 = N3.frac (56023274007121608663961) (3850742537629257133548441) := rfl
  have hBridge3 : q11EdgeS003G003082P03LogY = N3.frac (-236692361531) (1962330894021) := rfl
  have hInt4 : (1962330894021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1962330894021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3850742537629257133548441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-236692361531 : Int) * (-236692361531 : Int) * (3850742537629257133548441 : Int) = (56023274007121608663961 : Int) * 1962330894021 * 1962330894021 := rfl
  have hBridge8 : (q11EdgeS003G003082P03LogY * q11EdgeS003G003082P03LogY) = N3.frac (56023274007121608663961) (3850742537629257133548441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P03LogY ^ 2) = (q11EdgeS003G003082P03LogY * q11EdgeS003G003082P03LogY) := pow_two q11EdgeS003G003082P03LogY
  have hBridge10 : (q11EdgeS003G003082P03LogY ^ 2) = N3.frac (56023274007121608663961) (3850742537629257133548441) := hBridge9.trans hBridge8
  have hInt11 : (3850742537629257133548441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3850742537629257133548441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14828218091107410791127307557591234511860093530481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (56023274007121608663961 : Int) * (56023274007121608663961 : Int) * (14828218091107410791127307557591234511860093530481 : Int) = (3138607230477027667054439366590604379420209521 : Int) * 3850742537629257133548441 * 3850742537629257133548441 := rfl
  have hBridge15 : (q11EdgeS003G003082P03LogP1 * (q11EdgeS003G003082P03LogY ^ 2)) = N3.frac (3138607230477027667054439366590604379420209521) (14828218091107410791127307557591234511860093530481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14828218091107410791127307557591234511860093530481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14828218091107410791127307557591234511860093530481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3138607230477027667054439366590604379420209521 : Int) * 14828218091107410791127307557591234511860093530481 = (3138607230477027667054439366590604379420209521 : Int) * 14828218091107410791127307557591234511860093530481 := rfl
  have hBridge19 : (q11EdgeS003G003082P03LogP1 * (q11EdgeS003G003082P03LogY ^ 2)) = q11EdgeS003G003082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P03LogY ^ 2) 1 q11EdgeS003G003082P03LogP1 q11EdgeS003G003082P03LogP2 q11EdgeS003G003082P03LogP1_exact hBridge19
theorem q11EdgeS003G003082P03LogP3_exact : (q11EdgeS003G003082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G003082P03LogP3 := by
  have hBridge1 : q11EdgeS003G003082P03LogP3 = N3.frac (175835052873747604142307468955565873647617556286570027850651501772681) (57099650160671010180968130261881214866557837449678323969318383726923530121) := rfl
  have hBridge2 : q11EdgeS003G003082P03LogP2 = N3.frac (3138607230477027667054439366590604379420209521) (14828218091107410791127307557591234511860093530481) := rfl
  have hBridge3 : q11EdgeS003G003082P03LogY = N3.frac (-236692361531) (1962330894021) := rfl
  have hInt4 : (1962330894021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1962330894021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3850742537629257133548441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-236692361531 : Int) * (-236692361531 : Int) * (3850742537629257133548441 : Int) = (56023274007121608663961 : Int) * 1962330894021 * 1962330894021 := rfl
  have hBridge8 : (q11EdgeS003G003082P03LogY * q11EdgeS003G003082P03LogY) = N3.frac (56023274007121608663961) (3850742537629257133548441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P03LogY ^ 2) = (q11EdgeS003G003082P03LogY * q11EdgeS003G003082P03LogY) := pow_two q11EdgeS003G003082P03LogY
  have hBridge10 : (q11EdgeS003G003082P03LogY ^ 2) = N3.frac (56023274007121608663961) (3850742537629257133548441) := hBridge9.trans hBridge8
  have hInt11 : (14828218091107410791127307557591234511860093530481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3850742537629257133548441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (57099650160671010180968130261881214866557837449678323969318383726923530121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3138607230477027667054439366590604379420209521 : Int) * (56023274007121608663961 : Int) * (57099650160671010180968130261881214866557837449678323969318383726923530121 : Int) = (175835052873747604142307468955565873647617556286570027850651501772681 : Int) * 14828218091107410791127307557591234511860093530481 * 3850742537629257133548441 := rfl
  have hBridge15 : (q11EdgeS003G003082P03LogP2 * (q11EdgeS003G003082P03LogY ^ 2)) = N3.frac (175835052873747604142307468955565873647617556286570027850651501772681) (57099650160671010180968130261881214866557837449678323969318383726923530121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (57099650160671010180968130261881214866557837449678323969318383726923530121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (57099650160671010180968130261881214866557837449678323969318383726923530121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (175835052873747604142307468955565873647617556286570027850651501772681 : Int) * 57099650160671010180968130261881214866557837449678323969318383726923530121 = (175835052873747604142307468955565873647617556286570027850651501772681 : Int) * 57099650160671010180968130261881214866557837449678323969318383726923530121 := rfl
  have hBridge19 : (q11EdgeS003G003082P03LogP2 * (q11EdgeS003G003082P03LogY ^ 2)) = q11EdgeS003G003082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P03LogY ^ 2) 2 q11EdgeS003G003082P03LogP2 q11EdgeS003G003082P03LogP3 q11EdgeS003G003082P03LogP2_exact hBridge19
theorem q11EdgeS003G003082P03LogP4_exact : (q11EdgeS003G003082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G003082P03LogP4 := by
  have hBridge1 : q11EdgeS003G003082P03LogP4 = N3.frac (9850855347202677869681747794291183767714176768555270593201367854811138179576760959539049441) (219876051757445105553336665497241330035513298220651476810415443955270525367390156140757270876091361) := rfl
  have hBridge2 : q11EdgeS003G003082P03LogP3 = N3.frac (175835052873747604142307468955565873647617556286570027850651501772681) (57099650160671010180968130261881214866557837449678323969318383726923530121) := rfl
  have hBridge3 : q11EdgeS003G003082P03LogY = N3.frac (-236692361531) (1962330894021) := rfl
  have hInt4 : (1962330894021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1962330894021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3850742537629257133548441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-236692361531 : Int) * (-236692361531 : Int) * (3850742537629257133548441 : Int) = (56023274007121608663961 : Int) * 1962330894021 * 1962330894021 := rfl
  have hBridge8 : (q11EdgeS003G003082P03LogY * q11EdgeS003G003082P03LogY) = N3.frac (56023274007121608663961) (3850742537629257133548441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P03LogY ^ 2) = (q11EdgeS003G003082P03LogY * q11EdgeS003G003082P03LogY) := pow_two q11EdgeS003G003082P03LogY
  have hBridge10 : (q11EdgeS003G003082P03LogY ^ 2) = N3.frac (56023274007121608663961) (3850742537629257133548441) := hBridge9.trans hBridge8
  have hInt11 : (57099650160671010180968130261881214866557837449678323969318383726923530121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3850742537629257133548441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (219876051757445105553336665497241330035513298220651476810415443955270525367390156140757270876091361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (175835052873747604142307468955565873647617556286570027850651501772681 : Int) * (56023274007121608663961 : Int) * (219876051757445105553336665497241330035513298220651476810415443955270525367390156140757270876091361 : Int) = (9850855347202677869681747794291183767714176768555270593201367854811138179576760959539049441 : Int) * 57099650160671010180968130261881214866557837449678323969318383726923530121 * 3850742537629257133548441 := rfl
  have hBridge15 : (q11EdgeS003G003082P03LogP3 * (q11EdgeS003G003082P03LogY ^ 2)) = N3.frac (9850855347202677869681747794291183767714176768555270593201367854811138179576760959539049441) (219876051757445105553336665497241330035513298220651476810415443955270525367390156140757270876091361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (219876051757445105553336665497241330035513298220651476810415443955270525367390156140757270876091361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (219876051757445105553336665497241330035513298220651476810415443955270525367390156140757270876091361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9850855347202677869681747794291183767714176768555270593201367854811138179576760959539049441 : Int) * 219876051757445105553336665497241330035513298220651476810415443955270525367390156140757270876091361 = (9850855347202677869681747794291183767714176768555270593201367854811138179576760959539049441 : Int) * 219876051757445105553336665497241330035513298220651476810415443955270525367390156140757270876091361 := rfl
  have hBridge19 : (q11EdgeS003G003082P03LogP3 * (q11EdgeS003G003082P03LogY ^ 2)) = q11EdgeS003G003082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P03LogY ^ 2) 3 q11EdgeS003G003082P03LogP3 q11EdgeS003G003082P03LogP4 q11EdgeS003G003082P03LogP3_exact hBridge19
theorem q11EdgeS003G003082P03LogP5_exact : (q11EdgeS003G003082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G003082P03LogP5 := by
  have hBridge1 : q11EdgeS003G003082P03LogP5 = N3.frac (551877168320854692614981985000656317580573074684198597170692653430310237744629325665796494846196588267927933895801) (846686065508366048461526980339247405571558390996655472113443933159670060770143594456646005903168349445309563465482435118201) := rfl
  have hBridge2 : q11EdgeS003G003082P03LogP4 = N3.frac (9850855347202677869681747794291183767714176768555270593201367854811138179576760959539049441) (219876051757445105553336665497241330035513298220651476810415443955270525367390156140757270876091361) := rfl
  have hBridge3 : q11EdgeS003G003082P03LogY = N3.frac (-236692361531) (1962330894021) := rfl
  have hInt4 : (1962330894021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1962330894021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3850742537629257133548441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-236692361531 : Int) * (-236692361531 : Int) * (3850742537629257133548441 : Int) = (56023274007121608663961 : Int) * 1962330894021 * 1962330894021 := rfl
  have hBridge8 : (q11EdgeS003G003082P03LogY * q11EdgeS003G003082P03LogY) = N3.frac (56023274007121608663961) (3850742537629257133548441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P03LogY ^ 2) = (q11EdgeS003G003082P03LogY * q11EdgeS003G003082P03LogY) := pow_two q11EdgeS003G003082P03LogY
  have hBridge10 : (q11EdgeS003G003082P03LogY ^ 2) = N3.frac (56023274007121608663961) (3850742537629257133548441) := hBridge9.trans hBridge8
  have hInt11 : (219876051757445105553336665497241330035513298220651476810415443955270525367390156140757270876091361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3850742537629257133548441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (846686065508366048461526980339247405571558390996655472113443933159670060770143594456646005903168349445309563465482435118201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9850855347202677869681747794291183767714176768555270593201367854811138179576760959539049441 : Int) * (56023274007121608663961 : Int) * (846686065508366048461526980339247405571558390996655472113443933159670060770143594456646005903168349445309563465482435118201 : Int) = (551877168320854692614981985000656317580573074684198597170692653430310237744629325665796494846196588267927933895801 : Int) * 219876051757445105553336665497241330035513298220651476810415443955270525367390156140757270876091361 * 3850742537629257133548441 := rfl
  have hBridge15 : (q11EdgeS003G003082P03LogP4 * (q11EdgeS003G003082P03LogY ^ 2)) = N3.frac (551877168320854692614981985000656317580573074684198597170692653430310237744629325665796494846196588267927933895801) (846686065508366048461526980339247405571558390996655472113443933159670060770143594456646005903168349445309563465482435118201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (846686065508366048461526980339247405571558390996655472113443933159670060770143594456646005903168349445309563465482435118201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (846686065508366048461526980339247405571558390996655472113443933159670060770143594456646005903168349445309563465482435118201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (551877168320854692614981985000656317580573074684198597170692653430310237744629325665796494846196588267927933895801 : Int) * 846686065508366048461526980339247405571558390996655472113443933159670060770143594456646005903168349445309563465482435118201 = (551877168320854692614981985000656317580573074684198597170692653430310237744629325665796494846196588267927933895801 : Int) * 846686065508366048461526980339247405571558390996655472113443933159670060770143594456646005903168349445309563465482435118201 := rfl
  have hBridge19 : (q11EdgeS003G003082P03LogP4 * (q11EdgeS003G003082P03LogY ^ 2)) = q11EdgeS003G003082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P03LogY ^ 2) 4 q11EdgeS003G003082P03LogP4 q11EdgeS003G003082P03LogP5 q11EdgeS003G003082P03LogP4_exact hBridge19
theorem q11EdgeS003G003082P03LogP6_exact : (q11EdgeS003G003082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G003082P03LogP6 := by
  have hBridge1 : q11EdgeS003G003082P03LogP6 = N3.frac (30917965819113615581910974152003058247220070219608440610079804736508077296433300436056419384866032664855850960055461532891506485397927761) (3260370048471016918774607310788415987636001202021983297020775333469990219810633836584463115327425547839060074481271533077905257496847329576394274641) := rfl
  have hBridge2 : q11EdgeS003G003082P03LogP5 = N3.frac (551877168320854692614981985000656317580573074684198597170692653430310237744629325665796494846196588267927933895801) (846686065508366048461526980339247405571558390996655472113443933159670060770143594456646005903168349445309563465482435118201) := rfl
  have hBridge3 : q11EdgeS003G003082P03LogY = N3.frac (-236692361531) (1962330894021) := rfl
  have hInt4 : (1962330894021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1962330894021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3850742537629257133548441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-236692361531 : Int) * (-236692361531 : Int) * (3850742537629257133548441 : Int) = (56023274007121608663961 : Int) * 1962330894021 * 1962330894021 := rfl
  have hBridge8 : (q11EdgeS003G003082P03LogY * q11EdgeS003G003082P03LogY) = N3.frac (56023274007121608663961) (3850742537629257133548441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P03LogY ^ 2) = (q11EdgeS003G003082P03LogY * q11EdgeS003G003082P03LogY) := pow_two q11EdgeS003G003082P03LogY
  have hBridge10 : (q11EdgeS003G003082P03LogY ^ 2) = N3.frac (56023274007121608663961) (3850742537629257133548441) := hBridge9.trans hBridge8
  have hInt11 : (846686065508366048461526980339247405571558390996655472113443933159670060770143594456646005903168349445309563465482435118201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3850742537629257133548441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3260370048471016918774607310788415987636001202021983297020775333469990219810633836584463115327425547839060074481271533077905257496847329576394274641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (551877168320854692614981985000656317580573074684198597170692653430310237744629325665796494846196588267927933895801 : Int) * (56023274007121608663961 : Int) * (3260370048471016918774607310788415987636001202021983297020775333469990219810633836584463115327425547839060074481271533077905257496847329576394274641 : Int) = (30917965819113615581910974152003058247220070219608440610079804736508077296433300436056419384866032664855850960055461532891506485397927761 : Int) * 846686065508366048461526980339247405571558390996655472113443933159670060770143594456646005903168349445309563465482435118201 * 3850742537629257133548441 := rfl
  have hBridge15 : (q11EdgeS003G003082P03LogP5 * (q11EdgeS003G003082P03LogY ^ 2)) = N3.frac (30917965819113615581910974152003058247220070219608440610079804736508077296433300436056419384866032664855850960055461532891506485397927761) (3260370048471016918774607310788415987636001202021983297020775333469990219810633836584463115327425547839060074481271533077905257496847329576394274641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3260370048471016918774607310788415987636001202021983297020775333469990219810633836584463115327425547839060074481271533077905257496847329576394274641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3260370048471016918774607310788415987636001202021983297020775333469990219810633836584463115327425547839060074481271533077905257496847329576394274641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30917965819113615581910974152003058247220070219608440610079804736508077296433300436056419384866032664855850960055461532891506485397927761 : Int) * 3260370048471016918774607310788415987636001202021983297020775333469990219810633836584463115327425547839060074481271533077905257496847329576394274641 = (30917965819113615581910974152003058247220070219608440610079804736508077296433300436056419384866032664855850960055461532891506485397927761 : Int) * 3260370048471016918774607310788415987636001202021983297020775333469990219810633836584463115327425547839060074481271533077905257496847329576394274641 := rfl
  have hBridge19 : (q11EdgeS003G003082P03LogP5 * (q11EdgeS003G003082P03LogY ^ 2)) = q11EdgeS003G003082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P03LogY ^ 2) 5 q11EdgeS003G003082P03LogP5 q11EdgeS003G003082P03LogP6 q11EdgeS003G003082P03LogP5_exact hBridge19
def q11EdgeS003G003082P03LogPositive : QI := ⟨((628853701737 : Rat) / 549755813888), ((1257707403481 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G003082P03LogPositive_exact : logPos q11EdgeS003G003082P03LogArgument q11EdgeS003G003082P03LogK = q11EdgeS003G003082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G003082P03LogArgument q11EdgeS003G003082P03LogK q11EdgeS003G003082P03LogDown q11EdgeS003G003082P03LogUp q11EdgeS003G003082P03LogY q11EdgeS003G003082P03LogH0 q11EdgeS003G003082P03LogP6 q11EdgeS003G003082P03LogPositive
    q11EdgeS003G003082P03LogDown_exact q11EdgeS003G003082P03LogUp_exact q11EdgeS003G003082P03LogY_exact q11EdgeS003G003082P03LogH0_exact q11EdgeS003G003082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082P03LogDown = N3.frac (862819266245) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G003082P03LogUp = N3.frac (431409633123) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G003082P03LogY = N3.frac (-236692361531) (1962330894021) := rfl
  have hBridge7 : q11EdgeS003G003082P03LogH0 = N3.frac (109189637439924859628682210184541175917499297876681613372228329791124481605219296249377527416943342062674215763904614055515364) (108658045073573642885895962476870083715016660177904118921225304755490991132168427955269570757573271512148060644736912506835795) := rfl
  have hBridge8 : q11EdgeS003G003082P03LogP6 = N3.frac (30917965819113615581910974152003058247220070219608440610079804736508077296433300436056419384866032664855850960055461532891506485397927761) (3260370048471016918774607310788415987636001202021983297020775333469990219810633836584463115327425547839060074481271533077905257496847329576394274641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (862819266245 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 862819266244 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G003082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1962330894021 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1962330894020 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-236692361531 : Int) * 1 < (0 : Int) * 1962330894021 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 236692361530 rfl
  have hBridge16 : q11EdgeS003G003082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G003082P03LogY) = N3.frac (236692361531) (1962330894021) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-236692361531) (1962330894021))
  have hInt18 : (1962330894021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (108658045073573642885895962476870083715016660177904118921225304755490991132168427955269570757573271512148060644736912506835795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (213223038731799881365662010538830740910357755749816138592706354353610819437199454201814265782765676142847274407107911187878341876194281695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-236692361531 : Int) * (109189637439924859628682210184541175917499297876681613372228329791124481605219296249377527416943342062674215763904614055515364 : Int) * (213223038731799881365662010538830740910357755749816138592706354353610819437199454201814265782765676142847274407107911187878341876194281695 : Int) = (-25844353140369508168706476110107550237620614442466185086879831910001133515127524884395058053078018094441884738262010250227066640413062284 : Int) * 1962330894021 * 108658045073573642885895962476870083715016660177904118921225304755490991132168427955269570757573271512148060644736912506835795 := rfl
  have hBridge22 : (q11EdgeS003G003082P03LogY * q11EdgeS003G003082P03LogH0) = N3.frac (-25844353140369508168706476110107550237620614442466185086879831910001133515127524884395058053078018094441884738262010250227066640413062284) (213223038731799881365662010538830740910357755749816138592706354353610819437199454201814265782765676142847274407107911187878341876194281695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (213223038731799881365662010538830740910357755749816138592706354353610819437199454201814265782765676142847274407107911187878341876194281695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (213223038731799881365662010538830740910357755749816138592706354353610819437199454201814265782765676142847274407107911187878341876194281695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-25844353140369508168706476110107550237620614442466185086879831910001133515127524884395058053078018094441884738262010250227066640413062284 : Int) * (213223038731799881365662010538830740910357755749816138592706354353610819437199454201814265782765676142847274407107911187878341876194281695 : Int) = (-51688706280739016337412952220215100475241228884932370173759663820002267030255049768790116106156036188883769476524020500454133280826124568 : Int) * 1 * 213223038731799881365662010538830740910357755749816138592706354353610819437199454201814265782765676142847274407107911187878341876194281695 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G003082P03LogY * q11EdgeS003G003082P03LogH0)) = N3.frac (-51688706280739016337412952220215100475241228884932370173759663820002267030255049768790116106156036188883769476524020500454133280826124568) (213223038731799881365662010538830740910357755749816138592706354353610819437199454201814265782765676142847274407107911187878341876194281695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1962330894021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3260370048471016918774607310788415987636001202021983297020775333469990219810633836584463115327425547839060074481271533077905257496847329576394274641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6397924872055421734325991903972634943388203921089229116138307245938750312215127401867462722178765803431338460581160415325623097785724632836592212173859338821461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (236692361531 : Int) * (30917965819113615581910974152003058247220070219608440610079804736508077296433300436056419384866032664855850960055461532891506485397927761 : Int) * (6397924872055421734325991903972634943388203921089229116138307245938750312215127401867462722178765803431338460581160415325623097785724632836592212173859338821461 : Int) = (7318046343460740449278227237842304010468664036138767590140151345455456025949083803638605964956067633511716433438100740954219900841037490004833362091 : Int) * 1962330894021 * 3260370048471016918774607310788415987636001202021983297020775333469990219810633836584463115327425547839060074481271533077905257496847329576394274641 := rfl
  have hBridge32 : ((-q11EdgeS003G003082P03LogY) * q11EdgeS003G003082P03LogP6) = N3.frac (7318046343460740449278227237842304010468664036138767590140151345455456025949083803638605964956067633511716433438100740954219900841037490004833362091) (6397924872055421734325991903972634943388203921089229116138307245938750312215127401867462722178765803431338460581160415325623097785724632836592212173859338821461) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1962330894021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1962330894021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3850742537629257133548441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-236692361531 : Int) * (-236692361531 : Int) * (3850742537629257133548441 : Int) = (56023274007121608663961 : Int) * 1962330894021 * 1962330894021 := rfl
  have hBridge37 : (q11EdgeS003G003082P03LogY * q11EdgeS003G003082P03LogY) = N3.frac (56023274007121608663961) (3850742537629257133548441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G003082P03LogY ^ 2) = (q11EdgeS003G003082P03LogY * q11EdgeS003G003082P03LogY) := pow_two q11EdgeS003G003082P03LogY
  have hBridge39 : (q11EdgeS003G003082P03LogY ^ 2) = N3.frac (56023274007121608663961) (3850742537629257133548441) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3850742537629257133548441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3850742537629257133548441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3850742537629257133548441 - (56023274007121608663961 : Int) * 1) * (3850742537629257133548441 : Int) = (3794719263622135524884480 : Int) * 1 * 3850742537629257133548441 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G003082P03LogY ^ 2)) = N3.frac (3794719263622135524884480) (3850742537629257133548441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6397924872055421734325991903972634943388203921089229116138307245938750312215127401867462722178765803431338460581160415325623097785724632836592212173859338821461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3850742537629257133548441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6304843422261893981285177969556439103632725603040792074913945077356713704389188460057330252121323983794849099394164684579729217691758144186883370200873387950080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3794719263622135524884480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (7318046343460740449278227237842304010468664036138767590140151345455456025949083803638605964956067633511716433438100740954219900841037490004833362091 : Int) * 3850742537629257133548441 * (6304843422261893981285177969556439103632725603040792074913945077356713704389188460057330252121323983794849099394164684579729217691758144186883370200873387950080 : Int) = (7318046343460740449278227237842304010468664036138767590140151345455456025949083803638605964956067633511716433438100740954219900841037490004833362091 : Int) * 6397924872055421734325991903972634943388203921089229116138307245938750312215127401867462722178765803431338460581160415325623097785724632836592212173859338821461 * (3794719263622135524884480 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G003082P03LogY) * q11EdgeS003G003082P03LogP6) / ((1 : Rat) - (q11EdgeS003G003082P03LogY ^ 2))) = N3.frac (7318046343460740449278227237842304010468664036138767590140151345455456025949083803638605964956067633511716433438100740954219900841037490004833362091) (6304843422261893981285177969556439103632725603040792074913945077356713704389188460057330252121323983794849099394164684579729217691758144186883370200873387950080) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6304843422261893981285177969556439103632725603040792074913945077356713704389188460057330252121323983794849099394164684579729217691758144186883370200873387950080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3152421711130946990642588984778219551816362801520396037456972538678356852194594230028665126060661991897424549697082342289864608845879072093441685100436693975040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (7318046343460740449278227237842304010468664036138767590140151345455456025949083803638605964956067633511716433438100740954219900841037490004833362091 : Int) * (3152421711130946990642588984778219551816362801520396037456972538678356852194594230028665126060661991897424549697082342289864608845879072093441685100436693975040 : Int) = (7318046343460740449278227237842304010468664036138767590140151345455456025949083803638605964956067633511716433438100740954219900841037490004833362091 : Int) * 1 * 6304843422261893981285177969556439103632725603040792074913945077356713704389188460057330252121323983794849099394164684579729217691758144186883370200873387950080 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G003082P03LogY) * q11EdgeS003G003082P03LogP6) / ((1 : Rat) - (q11EdgeS003G003082P03LogY ^ 2)))) = N3.frac (7318046343460740449278227237842304010468664036138767590140151345455456025949083803638605964956067633511716433438100740954219900841037490004833362091) (3152421711130946990642588984778219551816362801520396037456972538678356852194594230028665126060661991897424549697082342289864608845879072093441685100436693975040) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G003082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G003082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G003082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G003082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((431409633123 : Int) * 1099511627776 - (862819266245 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G003082P03LogUp - q11EdgeS003G003082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (862819266245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (862819266245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (862819266245 : Int) = (1 : Int) * 1099511627776 * (862819266245 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G003082P03LogUp - q11EdgeS003G003082P03LogDown) / q11EdgeS003G003082P03LogDown) = N3.frac (1) (862819266245) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (213223038731799881365662010538830740910357755749816138592706354353610819437199454201814265782765676142847274407107911187878341876194281695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3152421711130946990642588984778219551816362801520396037456972538678356852194594230028665126060661991897424549697082342289864608845879072093441685100436693975040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (242736471757082918279479351827922905489859935717070494884186885478233477618983755712207214706670973376101690326675340356319574881132688551195009752733625436078080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-51688706280739016337412952220215100475241228884932370173759663820002267030255049768790116106156036188883769476524020500454133280826124568 : Int) * 3152421711130946990642588984778219551816362801520396037456972538678356852194594230028665126060661991897424549697082342289864608845879072093441685100436693975040 - (7318046343460740449278227237842304010468664036138767590140151345455456025949083803638605964956067633511716433438100740954219900841037490004833362091 : Int) * 213223038731799881365662010538830740910357755749816138592706354353610819437199454201814265782765676142847274407107911187878341876194281695) * (242736471757082918279479351827922905489859935717070494884186885478233477618983755712207214706670973376101690326675340356319574881132688551195009752733625436078080 : Int) = (-58843238831131533043592454017571785331585009027223360704088230517518498556216032322864920705832922926973433286077657563973711785439381997575187491498485455852399 : Int) * 213223038731799881365662010538830740910357755749816138592706354353610819437199454201814265782765676142847274407107911187878341876194281695 * 3152421711130946990642588984778219551816362801520396037456972538678356852194594230028665126060661991897424549697082342289864608845879072093441685100436693975040 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G003082P03LogY * q11EdgeS003G003082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G003082P03LogY) * q11EdgeS003G003082P03LogP6) / ((1 : Rat) - (q11EdgeS003G003082P03LogY ^ 2))))) = N3.frac (-58843238831131533043592454017571785331585009027223360704088230517518498556216032322864920705832922926973433286077657563973711785439381997575187491498485455852399) (242736471757082918279479351827922905489859935717070494884186885478233477618983755712207214706670973376101690326675340356319574881132688551195009752733625436078080) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G003082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (242736471757082918279479351827922905489859935717070494884186885478233477618983755712207214706670973376101690326675340356319574881132688551195009752733625436078080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (23149153876980106189678130324165621327386849948603677261751831577132556688211799212666245909373376214609307320277723346359212387192982535476208663247454208000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-58843238831131533043592454017571785331585009027223360704088230517518498556216032322864920705832922926973433286077657563973711785439381997575187491498485455852399 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 242736471757082918279479351827922905489859935717070494884186885478233477618983755712207214706670973376101690326675340356319574881132688551195009752733625436078080) * (23149153876980106189678130324165621327386849948603677261751831577132556688211799212666245909373376214609307320277723346359212387192982535476208663247454208000000000000000000000 : Int) = (26479812927613268298073962004908581823894371867866188182682269865071979195527396625561268925101406281082130523914965107872618080074199421776057659275541346620245832099785244097 : Int) * 242736471757082918279479351827922905489859935717070494884186885478233477618983755712207214706670973376101690326675340356319574881132688551195009752733625436078080 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G003082P03LogY * q11EdgeS003G003082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G003082P03LogY) * q11EdgeS003G003082P03LogP6) / ((1 : Rat) - (q11EdgeS003G003082P03LogY ^ 2))))) + ((q11EdgeS003G003082P03LogK : Rat) * L2.lo)) = N3.frac (26479812927613268298073962004908581823894371867866188182682269865071979195527396625561268925101406281082130523914965107872618080074199421776057659275541346620245832099785244097) (23149153876980106189678130324165621327386849948603677261751831577132556688211799212666245909373376214609307320277723346359212387192982535476208663247454208000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (213223038731799881365662010538830740910357755749816138592706354353610819437199454201814265782765676142847274407107911187878341876194281695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3152421711130946990642588984778219551816362801520396037456972538678356852194594230028665126060661991897424549697082342289864608845879072093441685100436693975040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (48547294351416583655895870365584581097971987143414098976837377095646695523796751142441442941334194675220338065335068071263914976226537710239001950546725087215616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-51688706280739016337412952220215100475241228884932370173759663820002267030255049768790116106156036188883769476524020500454133280826124568 : Int) * 3152421711130946990642588984778219551816362801520396037456972538678356852194594230028665126060661991897424549697082342289864608845879072093441685100436693975040 + (7318046343460740449278227237842304010468664036138767590140151345455456025949083803638605964956067633511716433438100740954219900841037490004833362091 : Int) * 213223038731799881365662010538830740910357755749816138592706354353610819437199454201814265782765676142847274407107911187878341876194281695) * (48547294351416583655895870365584581097971987143414098976837377095646695523796751142441442941334194675220338065335068071263914976226537710239001950546725087215616 : Int) = (-11768647766000910781339899997676587667391458841922237288504572061727383049803178418973752360014515521674039774103370646644848854266486426569133543607548223618077 : Int) * 213223038731799881365662010538830740910357755749816138592706354353610819437199454201814265782765676142847274407107911187878341876194281695 * 3152421711130946990642588984778219551816362801520396037456972538678356852194594230028665126060661991897424549697082342289864608845879072093441685100436693975040 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G003082P03LogY * q11EdgeS003G003082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G003082P03LogY) * q11EdgeS003G003082P03LogP6) / ((1 : Rat) - (q11EdgeS003G003082P03LogY ^ 2))))) = N3.frac (-11768647766000910781339899997676587667391458841922237288504572061727383049803178418973752360014515521674039774103370646644848854266486426569133543607548223618077) (48547294351416583655895870365584581097971987143414098976837377095646695523796751142441442941334194675220338065335068071263914976226537710239001950546725087215616) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (48547294351416583655895870365584581097971987143414098976837377095646695523796751142441442941334194675220338065335068071263914976226537710239001950546725087215616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (862819266245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (242736471757082918279479351827922905489859935717070494884186885478233477618983755712207214706670973376101690326675340356319574881132688551195009752733625436078080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-11768647766000910781339899997676587667391458841922237288504572061727383049803178418973752360014515521674039774103370646644848854266486426569133543607548223618077 : Int) * 862819266245 + (1 : Int) * 48547294351416583655895870365584581097971987143414098976837377095646695523796751142441442941334194675220338065335068071263914976226537710239001950546725087215616) * (242736471757082918279479351827922905489859935717070494884186885478233477618983755712207214706670973376101690326675340356319574881132688551195009752733625436078080 : Int) = (-58843238829723224454225084329677367064462020623858271755975276429488777595948071339209641329557118928950326485657249326284975273650826503922287477401150081658001 : Int) * 48547294351416583655895870365584581097971987143414098976837377095646695523796751142441442941334194675220338065335068071263914976226537710239001950546725087215616 * 862819266245 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G003082P03LogY * q11EdgeS003G003082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G003082P03LogY) * q11EdgeS003G003082P03LogP6) / ((1 : Rat) - (q11EdgeS003G003082P03LogY ^ 2))))) + ((q11EdgeS003G003082P03LogUp - q11EdgeS003G003082P03LogDown) / q11EdgeS003G003082P03LogDown)) = N3.frac (-58843238829723224454225084329677367064462020623858271755975276429488777595948071339209641329557118928950326485657249326284975273650826503922287477401150081658001) (242736471757082918279479351827922905489859935717070494884186885478233477618983755712207214706670973376101690326675340356319574881132688551195009752733625436078080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G003082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (242736471757082918279479351827922905489859935717070494884186885478233477618983755712207214706670973376101690326675340356319574881132688551195009752733625436078080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (23149153876980106189678130324165621327386849948603677261751831577132556688211799212666245909373376214609307320277723346359212387192982535476208663247454208000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-58843238829723224454225084329677367064462020623858271755975276429488777595948071339209641329557118928950326485657249326284975273650826503922287477401150081658001 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 242736471757082918279479351827922905489859935717070494884186885478233477618983755712207214706670973376101690326675340356319574881132688551195009752733625436078080) * (23149153876980106189678130324165621327386849948603677261751831577132556688211799212666245909373376214609307320277723346359212387192982535476208663247454208000000000000000000000 : Int) = (26479812927747575071245657965087775711956080995961904159310828401550390102322548789506633527334699004685142726161988707920772900749277448963933327215643041804647155371104371263 : Int) * 242736471757082918279479351827922905489859935717070494884186885478233477618983755712207214706670973376101690326675340356319574881132688551195009752733625436078080 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G003082P03LogY * q11EdgeS003G003082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G003082P03LogY) * q11EdgeS003G003082P03LogP6) / ((1 : Rat) - (q11EdgeS003G003082P03LogY ^ 2))))) + ((q11EdgeS003G003082P03LogUp - q11EdgeS003G003082P03LogDown) / q11EdgeS003G003082P03LogDown)) + ((q11EdgeS003G003082P03LogK : Rat) * L2.hi)) = N3.frac (26479812927747575071245657965087775711956080995961904159310828401550390102322548789506633527334699004685142726161988707920772900749277448963933327215643041804647155371104371263) (23149153876980106189678130324165621327386849948603677261751831577132556688211799212666245909373376214609307320277723346359212387192982535476208663247454208000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (23149153876980106189678130324165621327386849948603677261751831577132556688211799212666245909373376214609307320277723346359212387192982535476208663247454208000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1257707403474 : Int) * 23149153876980106189678130324165621327386849948603677261751831577132556688211799212666245909373376214609307320277723346359212387192982535476208663247454208000000000000000000000 ≤ (26479812927613268298073962004908581823894371867866188182682269865071979195527396625561268925101406281082130523914965107872618080074199421776057659275541346620245832099785244097 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7302908857842099849285788058155449532232875727127447720653506038360270642138690217170128718101031955642643449710354884967721049419649939302766241622412377314465797117965238272 rfl
  have hInt115 : (26479812927613268298073962004908581823894371867866188182682269865071979195527396625561268925101406281082130523914965107872618080074199421776057659275541346620245832099785244097 : Int) * 1099511627776 < ((1257707403474 : Int)+1) * 23149153876980106189678130324165621327386849948603677261751831577132556688211799212666245909373376214609307320277723346359212387192982535476208663247454208000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15846245019138006340392342266010171795153974221476229541098325538772286046073108995496117191272344258966663870567368461391491337773332596173442421625041830685534202882034761727 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G003082P03LogY * q11EdgeS003G003082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G003082P03LogY) * q11EdgeS003G003082P03LogP6) / ((1 : Rat) - (q11EdgeS003G003082P03LogY ^ 2))))) + ((q11EdgeS003G003082P03LogK : Rat) * L2.lo))) = N3.frac (1257707403474) 1099511627776 := root129_rdn_cert (1257707403474 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (23149153876980106189678130324165621327386849948603677261751831577132556688211799212666245909373376214609307320277723346359212387192982535476208663247454208000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1257707403481 : Int)-1) * 23149153876980106189678130324165621327386849948603677261751831577132556688211799212666245909373376214609307320277723346359212387192982535476208663247454208000000000000000000000 < (26479812927747575071245657965087775711956080995961904159310828401550390102322548789506633527334699004685142726161988707920772900749277448963933327215643041804647155371104371263 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16079844387314894218405754623401858537070144630541353122020367387694905678044547072511100690905176777402242868078313672528867595413714154769986001315766563410948602170167001087 rfl
  have hInt119 : (26479812927747575071245657965087775711956080995961904159310828401550390102322548789506633527334699004685142726161988707920772900749277448963933327215643041804647155371104371263 : Int) * 1099511627776 ≤ (1257707403481 : Int) * 23149153876980106189678130324165621327386849948603677261751831577132556688211799212666245909373376214609307320277723346359212387192982535476208663247454208000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7069309489665211971272375700763762790316705318062324139731464189437651010167252140155145218468199437207064452199409673830344791779268380706222661931687644589051397829832998912 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G003082P03LogY * q11EdgeS003G003082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G003082P03LogY) * q11EdgeS003G003082P03LogP6) / ((1 : Rat) - (q11EdgeS003G003082P03LogY ^ 2))))) + ((q11EdgeS003G003082P03LogUp - q11EdgeS003G003082P03LogDown) / q11EdgeS003G003082P03LogDown)) + ((q11EdgeS003G003082P03LogK : Rat) * L2.hi))) = N3.frac (1257707403481) 1099511627776 := root129_rup_cert (1257707403481 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G003082P03LogPositive.lo = N3.frac (628853701737) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G003082P03LogPositive.hi = N3.frac (1257707403481) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1257707403474 : Int) * 549755813888 = (628853701737 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G003082P03LogY * q11EdgeS003G003082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G003082P03LogY) * q11EdgeS003G003082P03LogP6) / ((1 : Rat) - (q11EdgeS003G003082P03LogY ^ 2))))) + ((q11EdgeS003G003082P03LogK : Rat) * L2.lo))) = q11EdgeS003G003082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1257707403481 : Int) * 1099511627776 = (1257707403481 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G003082P03LogY * q11EdgeS003G003082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G003082P03LogY) * q11EdgeS003G003082P03LogP6) / ((1 : Rat) - (q11EdgeS003G003082P03LogY ^ 2))))) + ((q11EdgeS003G003082P03LogUp - q11EdgeS003G003082P03LogDown) / q11EdgeS003G003082P03LogDown)) + ((q11EdgeS003G003082P03LogK : Rat) * L2.hi))) = q11EdgeS003G003082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G003082P03LogValue : QI := ⟨((628853701737 : Rat) / 549755813888), ((1257707403481 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G003082P03LogValue_exact : logI q11EdgeS003G003082P03LogArgument = q11EdgeS003G003082P03LogValue := by
  refine q11LogI082_exact q11EdgeS003G003082P03LogArgument q11EdgeS003G003082P03LogK q11EdgeS003G003082P03LogPositive q11EdgeS003G003082P03LogValue q11EdgeS003G003082P03LogK_exact q11EdgeS003G003082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082P03LogArgument = N3.frac (19505862647184195701652337666902515107521) (6214199088210672401455057092198376562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6214199088210672401455057092198376562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6214199088210672401455057092198376562499 rfl
  have hInt7 : (0 : Int) * 6214199088210672401455057092198376562500 < (19505862647184195701652337666902515107521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19505862647184195701652337666902515107520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G003082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G003082P03LogPositive.lo = N3.frac (628853701737) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G003082P03LogPositive.hi = N3.frac (1257707403481) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G003082P03LogValue.lo = N3.frac (628853701737) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G003082P03LogValue.hi = N3.frac (1257707403481) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (628853701737 : Int) * 549755813888 = (628853701737 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G003082P03LogPositive.lo = q11EdgeS003G003082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1257707403481 : Int) * 1099511627776 = (1257707403481 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G003082P03LogPositive.hi = q11EdgeS003G003082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G003082P03AtanMagnitude : Rat := ((46208403522490397237 : Rat) / 5665819959375000000)
def q11EdgeS003G003082P03AtanReduced : Rat := ((5665819959375000000 : Rat) / 46208403522490397237)
def q11EdgeS003G003082P03AtanRatio : Rat := ((5665819959375000000 : Rat) / 46208403522490397237)
def q11EdgeS003G003082P03AtanDown : Rat := ((8426003783 : Rat) / 68719476736)
def q11EdgeS003G003082P03AtanUp : Rat := ((134816060529 : Rat) / 1099511627776)
def q11EdgeS003G003082P03AtanIndex : Nat := 0
theorem q11EdgeS003G003082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G003082P03AtanArgument = q11EdgeS003G003082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G003082P03AtanArgument = N3.frac (46208403522490397237) (5665819959375000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5665819959375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5665819959374999999 rfl
  have hInt5 : (0 : Int) * 5665819959375000000 ≤ (46208403522490397237 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46208403522490397237 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G003082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G003082P03AtanMagnitude = N3.frac (46208403522490397237) (5665819959375000000) := rfl
  have hInt8 : (5665819959375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5665819959375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (46208403522490397237 : Int) * 5665819959375000000 = (46208403522490397237 : Int) * 5665819959375000000 := rfl
  have hBridge11 : q11EdgeS003G003082P03AtanArgument = q11EdgeS003G003082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G003082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G003082P03AtanMagnitude = q11EdgeS003G003082P03AtanReduced := by
  have hBridge1 : q11EdgeS003G003082P03AtanMagnitude = N3.frac (46208403522490397237) (5665819959375000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5665819959375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5665819959374999999 rfl
  have hInt5 : (1 : Int) * 5665819959375000000 < (46208403522490397237 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40542583563115397236 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G003082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5665819959375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (46208403522490397237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (46208403522490397237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5665819959375000000 * (46208403522490397237 : Int) = (5665819959375000000 : Int) * 1 * (46208403522490397237 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G003082P03AtanMagnitude) = N3.frac (5665819959375000000) (46208403522490397237) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G003082P03AtanReduced = N3.frac (5665819959375000000) (46208403522490397237) := rfl
  have hInt14 : (46208403522490397237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (46208403522490397237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5665819959375000000 : Int) * 46208403522490397237 = (5665819959375000000 : Int) * 46208403522490397237 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G003082P03AtanMagnitude) = q11EdgeS003G003082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G003082P03AtanIndex_exact : atIdx q11EdgeS003G003082P03AtanReduced = q11EdgeS003G003082P03AtanIndex := by
  have hBridge1 : q11EdgeS003G003082P03AtanReduced = N3.frac (5665819959375000000) (46208403522490397237) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (46208403522490397237 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46208403522490397236 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (5665819959375000000 : Int) * 8 < (1 : Int) * 46208403522490397237 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 881843847490397236 rfl
  have hBridge13 : q11EdgeS003G003082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G003082P03AtanIndex]
theorem q11EdgeS003G003082P03AtanRatio_exact : (q11EdgeS003G003082P03AtanReduced - (q11EdgeS003G003082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G003082P03AtanReduced * ((q11EdgeS003G003082P03AtanIndex : Rat) / 4)) = q11EdgeS003G003082P03AtanRatio := by
  have hBridge1 : q11EdgeS003G003082P03AtanReduced = N3.frac (5665819959375000000) (46208403522490397237) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G003082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G003082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G003082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G003082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (46208403522490397237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46208403522490397237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5665819959375000000 : Int) * 1 - (0 : Int) * 46208403522490397237) * (46208403522490397237 : Int) = (5665819959375000000 : Int) * 46208403522490397237 * 1 := rfl
  have hBridge16 : (q11EdgeS003G003082P03AtanReduced - ((q11EdgeS003G003082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (5665819959375000000) (46208403522490397237) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (46208403522490397237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5665819959375000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 46208403522490397237 * 1 := rfl
  have hBridge22 : (q11EdgeS003G003082P03AtanReduced * ((q11EdgeS003G003082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G003082P03AtanReduced * ((q11EdgeS003G003082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (46208403522490397237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (46208403522490397237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5665819959375000000 : Int) * 1 * (46208403522490397237 : Int) = (5665819959375000000 : Int) * 46208403522490397237 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G003082P03AtanReduced - ((q11EdgeS003G003082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G003082P03AtanReduced * ((q11EdgeS003G003082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (5665819959375000000) (46208403522490397237) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G003082P03AtanRatio = N3.frac (5665819959375000000) (46208403522490397237) := rfl
  have hInt35 : (46208403522490397237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (46208403522490397237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (5665819959375000000 : Int) * 46208403522490397237 = (5665819959375000000 : Int) * 46208403522490397237 := rfl
  have hBridge38 : ((q11EdgeS003G003082P03AtanReduced - ((q11EdgeS003G003082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G003082P03AtanReduced * ((q11EdgeS003G003082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G003082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G003082P03AtanDown_exact : rdn q11EdgeS003G003082P03AtanRatio = q11EdgeS003G003082P03AtanDown := by
  have hBridge1 : q11EdgeS003G003082P03AtanRatio = N3.frac (5665819959375000000) (46208403522490397237) := rfl
  have hInt2 : 0 < (46208403522490397237 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (134816060528 : Int) * 46208403522490397237 ≤ (5665819959375000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27842638397844038864 rfl
  have hInt4 : (5665819959375000000 : Int) * 1099511627776 < ((134816060528 : Int)+1) * 46208403522490397237 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18365765124646358372 rfl
  have hBridge5 : (rdn q11EdgeS003G003082P03AtanRatio) = N3.frac (134816060528) 1099511627776 := root129_rdn_cert (134816060528 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G003082P03AtanDown = N3.frac (8426003783) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (134816060528 : Int) * 68719476736 = (8426003783 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G003082P03AtanRatio) = q11EdgeS003G003082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G003082P03AtanUp_exact : rup q11EdgeS003G003082P03AtanRatio = q11EdgeS003G003082P03AtanUp := by
  have hBridge1 : q11EdgeS003G003082P03AtanRatio = N3.frac (5665819959375000000) (46208403522490397237) := rfl
  have hInt2 : 0 < (46208403522490397237 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((134816060529 : Int)-1) * 46208403522490397237 < (5665819959375000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27842638397844038863 rfl
  have hInt4 : (5665819959375000000 : Int) * 1099511627776 ≤ (134816060529 : Int) * 46208403522490397237 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18365765124646358373 rfl
  have hBridge5 : (rup q11EdgeS003G003082P03AtanRatio) = N3.frac (134816060529) 1099511627776 := root129_rup_cert (134816060529 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G003082P03AtanUp = N3.frac (134816060529) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (134816060529 : Int) * 1099511627776 = (134816060529 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G003082P03AtanRatio) = q11EdgeS003G003082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G003082P03AtanH0 : Rat := ((8097282439434506786315808781185074409351255848750394123883514790926939545645659706351543730541727822190094960373 : Rat) / (3465 * 2 ^ 360))
def q11EdgeS003G003082P03AtanH1 : Rat := ((569281837349608762291216288746809197525978199372794795934109852438920742981135264467943803 : Rat) / (3465 * 2 ^ 288))
def q11EdgeS003G003082P03AtanH2 : Rat := ((72206737327305673607494885587182712022900425961214236810498168521493 : Rat) / (3465 * 2 ^ 216))
def q11EdgeS003G003082P03AtanH3 : Rat := ((2182275052684832014072203039578867937835543519 : Rat) / (693 * 2 ^ 144))
def q11EdgeS003G003082P03AtanH4 : Rat := ((51307053453805924550855 : Rat) / (99 * 2 ^ 72))
def q11EdgeS003G003082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G003082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G003082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G003082P03AtanP1 : Rat := ((70997539751130311089 : Rat) / (1 * 2 ^ 72))
def q11EdgeS003G003082P03AtanP2 : Rat := ((5040650650713328675443564178657916365921 : Rat) / (1 * 2 ^ 144))
def q11EdgeS003G003082P03AtanP3 : Rat := ((357873794945580421815895637817897061426471962865785087997969 : Rat) / (1 * 2 ^ 216))
def q11EdgeS003G003082P03AtanP4 : Rat := ((25408158982536703803585319430147554235926431697014956117867845100422695170178241 : Rat) / (1 * 2 ^ 288))
def q11EdgeS003G003082P03AtanP5 : Rat := ((1803916777365688307978061102417049294739970653943575871258165110862977458500404770920698957908814449 : Rat) / (1 * 2 ^ 360))
def q11EdgeS003G003082P03AtanP6 : Rat := ((128073653108751343068872216949408528013792087937696740378479465358153339319837800895432013185474801490006924972548124961 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS003G003082P03AtanH6_exact : hsum (-q11EdgeS003G003082P03AtanDown ^ 2) 6 0 = q11EdgeS003G003082P03AtanH6 := by
  have hBridge1 : q11EdgeS003G003082P03AtanDown = N3.frac (8426003783) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8426003783 : Int) * (8426003783 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (70997539751130311089 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G003082P03AtanDown * q11EdgeS003G003082P03AtanDown) = N3.frac (70997539751130311089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P03AtanDown ^ 2) = (q11EdgeS003G003082P03AtanDown * q11EdgeS003G003082P03AtanDown) := pow_two q11EdgeS003G003082P03AtanDown
  have hBridge8 : (q11EdgeS003G003082P03AtanDown ^ 2) = N3.frac (70997539751130311089) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082P03AtanDown ^ 2)) = N3.frac (-70997539751130311089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (70997539751130311089) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G003082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G003082P03AtanH5_exact : hsum (-q11EdgeS003G003082P03AtanDown ^ 2) 5 1 = q11EdgeS003G003082P03AtanH5 := by
  have hBridge1 : q11EdgeS003G003082P03AtanDown = N3.frac (8426003783) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8426003783 : Int) * (8426003783 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (70997539751130311089 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G003082P03AtanDown * q11EdgeS003G003082P03AtanDown) = N3.frac (70997539751130311089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P03AtanDown ^ 2) = (q11EdgeS003G003082P03AtanDown * q11EdgeS003G003082P03AtanDown) := pow_two q11EdgeS003G003082P03AtanDown
  have hBridge8 : (q11EdgeS003G003082P03AtanDown ^ 2) = N3.frac (70997539751130311089) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082P03AtanDown ^ 2)) = N3.frac (-70997539751130311089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (70997539751130311089) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-70997539751130311089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G003082P03AtanDown ^ 2)) * q11EdgeS003G003082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G003082P03AtanDown ^ 2)) * q11EdgeS003G003082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G003082P03AtanDown ^ 2)) * q11EdgeS003G003082P03AtanH6)) = q11EdgeS003G003082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082P03AtanDown ^ 2) 5 0 q11EdgeS003G003082P03AtanH6 q11EdgeS003G003082P03AtanH5 q11EdgeS003G003082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d8b9325ff04cf997 : q11EdgeS003G003082P03AtanH4 = N3.frac (51307053453805924550855) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS003G003082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P03AtanH4_exact : hsum (-q11EdgeS003G003082P03AtanDown ^ 2) 4 2 = q11EdgeS003G003082P03AtanH4 := by
  have hBridge1 : q11EdgeS003G003082P03AtanDown = N3.frac (8426003783) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8426003783 : Int) * (8426003783 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (70997539751130311089 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G003082P03AtanDown * q11EdgeS003G003082P03AtanDown) = N3.frac (70997539751130311089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P03AtanDown ^ 2) = (q11EdgeS003G003082P03AtanDown * q11EdgeS003G003082P03AtanDown) := pow_two q11EdgeS003G003082P03AtanDown
  have hBridge8 : (q11EdgeS003G003082P03AtanDown ^ 2) = N3.frac (70997539751130311089) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082P03AtanDown ^ 2)) = N3.frac (-70997539751130311089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (70997539751130311089) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082P03AtanH4 = N3.frac (51307053453805924550855) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_d8b9325ff04cf997
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-70997539751130311089 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-70997539751130311089 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G003082P03AtanDown ^ 2)) * q11EdgeS003G003082P03AtanH5) = N3.frac (-70997539751130311089) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-70997539751130311089 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51307053453805924550855 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G003082P03AtanDown ^ 2)) * q11EdgeS003G003082P03AtanH5)) = N3.frac (51307053453805924550855) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51307053453805924550855 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51307053453805924550855 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G003082P03AtanDown ^ 2)) * q11EdgeS003G003082P03AtanH5)) = q11EdgeS003G003082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082P03AtanDown ^ 2) 4 1 q11EdgeS003G003082P03AtanH5 q11EdgeS003G003082P03AtanH4 q11EdgeS003G003082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5e90109b0ba32d86 : q11EdgeS003G003082P03AtanH3 = N3.frac (2182275052684832014072203039578867937835543519) (((693 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS003G003082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P03AtanH3_exact : hsum (-q11EdgeS003G003082P03AtanDown ^ 2) 3 3 = q11EdgeS003G003082P03AtanH3 := by
  have hBridge1 : q11EdgeS003G003082P03AtanDown = N3.frac (8426003783) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8426003783 : Int) * (8426003783 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (70997539751130311089 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G003082P03AtanDown * q11EdgeS003G003082P03AtanDown) = N3.frac (70997539751130311089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P03AtanDown ^ 2) = (q11EdgeS003G003082P03AtanDown * q11EdgeS003G003082P03AtanDown) := pow_two q11EdgeS003G003082P03AtanDown
  have hBridge8 : (q11EdgeS003G003082P03AtanDown ^ 2) = N3.frac (70997539751130311089) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082P03AtanDown ^ 2)) = N3.frac (-70997539751130311089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (70997539751130311089) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082P03AtanH3 = N3.frac (2182275052684832014072203039578867937835543519) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_5e90109b0ba32d86
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082P03AtanH4 = N3.frac (51307053453805924550855) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_d8b9325ff04cf997
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-70997539751130311089 : Int) * (51307053453805924550855 : Int) * (((99 * 2 ^ 144 : Nat) : Int) : Int) = (-3642674567099953848547581344759978750931095 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G003082P03AtanDown ^ 2)) * q11EdgeS003G003082P03AtanH4) = N3.frac (-3642674567099953848547581344759978750931095) (((99 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 144 : Nat) : Int) + (-3642674567099953848547581344759978750931095 : Int) * 7) * (((693 * 2 ^ 144 : Nat) : Int) : Int) = (2182275052684832014072203039578867937835543519 : Int) * 7 * ((99 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G003082P03AtanDown ^ 2)) * q11EdgeS003G003082P03AtanH4)) = N3.frac (2182275052684832014072203039578867937835543519) (((693 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (2182275052684832014072203039578867937835543519 : Int) * ((693 * 2 ^ 144 : Nat) : Int) = (2182275052684832014072203039578867937835543519 : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G003082P03AtanDown ^ 2)) * q11EdgeS003G003082P03AtanH4)) = q11EdgeS003G003082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082P03AtanDown ^ 2) 3 2 q11EdgeS003G003082P03AtanH4 q11EdgeS003G003082P03AtanH3 q11EdgeS003G003082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_350c5067aab62937 : q11EdgeS003G003082P03AtanH2 = N3.frac (72206737327305673607494885587182712022900425961214236810498168521493) (((3465 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS003G003082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P03AtanH2_exact : hsum (-q11EdgeS003G003082P03AtanDown ^ 2) 2 4 = q11EdgeS003G003082P03AtanH2 := by
  have hBridge1 : q11EdgeS003G003082P03AtanDown = N3.frac (8426003783) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8426003783 : Int) * (8426003783 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (70997539751130311089 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G003082P03AtanDown * q11EdgeS003G003082P03AtanDown) = N3.frac (70997539751130311089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P03AtanDown ^ 2) = (q11EdgeS003G003082P03AtanDown * q11EdgeS003G003082P03AtanDown) := pow_two q11EdgeS003G003082P03AtanDown
  have hBridge8 : (q11EdgeS003G003082P03AtanDown ^ 2) = N3.frac (70997539751130311089) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082P03AtanDown ^ 2)) = N3.frac (-70997539751130311089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (70997539751130311089) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082P03AtanH2 = N3.frac (72206737327305673607494885587182712022900425961214236810498168521493) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_350c5067aab62937
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082P03AtanH3 = N3.frac (2182275052684832014072203039578867937835543519) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_5e90109b0ba32d86
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-70997539751130311089 : Int) * (2182275052684832014072203039578867937835543519 : Int) * (((693 * 2 ^ 216 : Nat) : Int) : Int) = (-154936159800891354832461519520179514818775030273259457747867782191 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G003082P03AtanDown ^ 2)) * q11EdgeS003G003082P03AtanH3) = N3.frac (-154936159800891354832461519520179514818775030273259457747867782191) (((693 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 216 : Nat) : Int) + (-154936159800891354832461519520179514818775030273259457747867782191 : Int) * 5) * (((3465 * 2 ^ 216 : Nat) : Int) : Int) = (72206737327305673607494885587182712022900425961214236810498168521493 : Int) * 5 * ((693 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G003082P03AtanDown ^ 2)) * q11EdgeS003G003082P03AtanH3)) = N3.frac (72206737327305673607494885587182712022900425961214236810498168521493) (((3465 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (72206737327305673607494885587182712022900425961214236810498168521493 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) = (72206737327305673607494885587182712022900425961214236810498168521493 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G003082P03AtanDown ^ 2)) * q11EdgeS003G003082P03AtanH3)) = q11EdgeS003G003082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082P03AtanDown ^ 2) 2 3 q11EdgeS003G003082P03AtanH3 q11EdgeS003G003082P03AtanH2 q11EdgeS003G003082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7fc937d560e0a653 : q11EdgeS003G003082P03AtanH1 = N3.frac (569281837349608762291216288746809197525978199372794795934109852438920742981135264467943803) (((3465 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS003G003082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P03AtanH1_exact : hsum (-q11EdgeS003G003082P03AtanDown ^ 2) 1 5 = q11EdgeS003G003082P03AtanH1 := by
  have hBridge1 : q11EdgeS003G003082P03AtanDown = N3.frac (8426003783) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8426003783 : Int) * (8426003783 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (70997539751130311089 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G003082P03AtanDown * q11EdgeS003G003082P03AtanDown) = N3.frac (70997539751130311089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P03AtanDown ^ 2) = (q11EdgeS003G003082P03AtanDown * q11EdgeS003G003082P03AtanDown) := pow_two q11EdgeS003G003082P03AtanDown
  have hBridge8 : (q11EdgeS003G003082P03AtanDown ^ 2) = N3.frac (70997539751130311089) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082P03AtanDown ^ 2)) = N3.frac (-70997539751130311089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (70997539751130311089) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082P03AtanH1 = N3.frac (569281837349608762291216288746809197525978199372794795934109852438920742981135264467943803) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_7fc937d560e0a653
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082P03AtanH2 = N3.frac (72206737327305673607494885587182712022900425961214236810498168521493) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_350c5067aab62937
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-70997539751130311089 : Int) * (72206737327305673607494885587182712022900425961214236810498168521493 : Int) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (-5126500703694809398250207862768872790048654798141817709626040872678476068340784272735877 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G003082P03AtanDown ^ 2)) * q11EdgeS003G003082P03AtanH2) = N3.frac (-5126500703694809398250207862768872790048654798141817709626040872678476068340784272735877) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) + (-5126500703694809398250207862768872790048654798141817709626040872678476068340784272735877 : Int) * 3) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (569281837349608762291216288746809197525978199372794795934109852438920742981135264467943803 : Int) * 3 * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G003082P03AtanDown ^ 2)) * q11EdgeS003G003082P03AtanH2)) = N3.frac (569281837349608762291216288746809197525978199372794795934109852438920742981135264467943803) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (569281837349608762291216288746809197525978199372794795934109852438920742981135264467943803 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) = (569281837349608762291216288746809197525978199372794795934109852438920742981135264467943803 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G003082P03AtanDown ^ 2)) * q11EdgeS003G003082P03AtanH2)) = q11EdgeS003G003082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082P03AtanDown ^ 2) 1 4 q11EdgeS003G003082P03AtanH2 q11EdgeS003G003082P03AtanH1 q11EdgeS003G003082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8d8261ac0f6e9523 : q11EdgeS003G003082P03AtanH0 = N3.frac (8097282439434506786315808781185074409351255848750394123883514790926939545645659706351543730541727822190094960373) (((3465 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS003G003082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P03AtanH0_exact : hsum (-q11EdgeS003G003082P03AtanDown ^ 2) 0 6 = q11EdgeS003G003082P03AtanH0 := by
  have hBridge1 : q11EdgeS003G003082P03AtanDown = N3.frac (8426003783) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8426003783 : Int) * (8426003783 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (70997539751130311089 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G003082P03AtanDown * q11EdgeS003G003082P03AtanDown) = N3.frac (70997539751130311089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P03AtanDown ^ 2) = (q11EdgeS003G003082P03AtanDown * q11EdgeS003G003082P03AtanDown) := pow_two q11EdgeS003G003082P03AtanDown
  have hBridge8 : (q11EdgeS003G003082P03AtanDown ^ 2) = N3.frac (70997539751130311089) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082P03AtanDown ^ 2)) = N3.frac (-70997539751130311089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (70997539751130311089) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082P03AtanH0 = N3.frac (8097282439434506786315808781185074409351255848750394123883514790926939545645659706351543730541727822190094960373) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_8d8261ac0f6e9523
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082P03AtanH1 = N3.frac (569281837349608762291216288746809197525978199372794795934109852438920742981135264467943803) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_7fc937d560e0a653
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-70997539751130311089 : Int) * (569281837349608762291216288746809197525978199372794795934109852438920742981135264467943803 : Int) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (-40417609876825348321241486689978390505484183216934228117248425432164726376458550250173298861495733815559731467 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G003082P03AtanDown ^ 2)) * q11EdgeS003G003082P03AtanH1) = N3.frac (-40417609876825348321241486689978390505484183216934228117248425432164726376458550250173298861495733815559731467) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) + (-40417609876825348321241486689978390505484183216934228117248425432164726376458550250173298861495733815559731467 : Int) * 1) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (8097282439434506786315808781185074409351255848750394123883514790926939545645659706351543730541727822190094960373 : Int) * 1 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G003082P03AtanDown ^ 2)) * q11EdgeS003G003082P03AtanH1)) = N3.frac (8097282439434506786315808781185074409351255848750394123883514790926939545645659706351543730541727822190094960373) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8097282439434506786315808781185074409351255848750394123883514790926939545645659706351543730541727822190094960373 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) = (8097282439434506786315808781185074409351255848750394123883514790926939545645659706351543730541727822190094960373 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G003082P03AtanDown ^ 2)) * q11EdgeS003G003082P03AtanH1)) = q11EdgeS003G003082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082P03AtanDown ^ 2) 0 5 q11EdgeS003G003082P03AtanH1 q11EdgeS003G003082P03AtanH0 q11EdgeS003G003082P03AtanH1_exact hBridge33
theorem q11EdgeS003G003082P03AtanP0_exact : (q11EdgeS003G003082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G003082P03AtanP0 := by
  have hBridge1 : q11EdgeS003G003082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G003082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c41bbab237e5aa45 : q11EdgeS003G003082P03AtanP1 = N3.frac (70997539751130311089) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS003G003082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P03AtanP1_exact : (q11EdgeS003G003082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G003082P03AtanP1 := by
  have hBridge1 : q11EdgeS003G003082P03AtanP1 = N3.frac (70997539751130311089) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_c41bbab237e5aa45
  have hBridge2 : q11EdgeS003G003082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G003082P03AtanDown = N3.frac (8426003783) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8426003783 : Int) * (8426003783 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (70997539751130311089 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G003082P03AtanDown * q11EdgeS003G003082P03AtanDown) = N3.frac (70997539751130311089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P03AtanDown ^ 2) = (q11EdgeS003G003082P03AtanDown * q11EdgeS003G003082P03AtanDown) := pow_two q11EdgeS003G003082P03AtanDown
  have hBridge10 : (q11EdgeS003G003082P03AtanDown ^ 2) = N3.frac (70997539751130311089) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (70997539751130311089 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (70997539751130311089 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082P03AtanP0 * (q11EdgeS003G003082P03AtanDown ^ 2)) = N3.frac (70997539751130311089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (70997539751130311089 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (70997539751130311089 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082P03AtanP0 * (q11EdgeS003G003082P03AtanDown ^ 2)) = q11EdgeS003G003082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P03AtanDown ^ 2) 0 q11EdgeS003G003082P03AtanP0 q11EdgeS003G003082P03AtanP1 q11EdgeS003G003082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_687f3a9bdd0f0093 : q11EdgeS003G003082P03AtanP2 = N3.frac (5040650650713328675443564178657916365921) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS003G003082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P03AtanP2_exact : (q11EdgeS003G003082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G003082P03AtanP2 := by
  have hBridge1 : q11EdgeS003G003082P03AtanP2 = N3.frac (5040650650713328675443564178657916365921) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_687f3a9bdd0f0093
  have hBridge2 : q11EdgeS003G003082P03AtanP1 = N3.frac (70997539751130311089) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_c41bbab237e5aa45
  have hBridge3 : q11EdgeS003G003082P03AtanDown = N3.frac (8426003783) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8426003783 : Int) * (8426003783 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (70997539751130311089 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G003082P03AtanDown * q11EdgeS003G003082P03AtanDown) = N3.frac (70997539751130311089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P03AtanDown ^ 2) = (q11EdgeS003G003082P03AtanDown * q11EdgeS003G003082P03AtanDown) := pow_two q11EdgeS003G003082P03AtanDown
  have hBridge10 : (q11EdgeS003G003082P03AtanDown ^ 2) = N3.frac (70997539751130311089) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (70997539751130311089 : Int) * (70997539751130311089 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (5040650650713328675443564178657916365921 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082P03AtanP1 * (q11EdgeS003G003082P03AtanDown ^ 2)) = N3.frac (5040650650713328675443564178657916365921) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5040650650713328675443564178657916365921 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (5040650650713328675443564178657916365921 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082P03AtanP1 * (q11EdgeS003G003082P03AtanDown ^ 2)) = q11EdgeS003G003082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P03AtanDown ^ 2) 1 q11EdgeS003G003082P03AtanP1 q11EdgeS003G003082P03AtanP2 q11EdgeS003G003082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_406e1f5bca0878ec : q11EdgeS003G003082P03AtanP3 = N3.frac (357873794945580421815895637817897061426471962865785087997969) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS003G003082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P03AtanP3_exact : (q11EdgeS003G003082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G003082P03AtanP3 := by
  have hBridge1 : q11EdgeS003G003082P03AtanP3 = N3.frac (357873794945580421815895637817897061426471962865785087997969) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_406e1f5bca0878ec
  have hBridge2 : q11EdgeS003G003082P03AtanP2 = N3.frac (5040650650713328675443564178657916365921) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_687f3a9bdd0f0093
  have hBridge3 : q11EdgeS003G003082P03AtanDown = N3.frac (8426003783) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8426003783 : Int) * (8426003783 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (70997539751130311089 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G003082P03AtanDown * q11EdgeS003G003082P03AtanDown) = N3.frac (70997539751130311089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P03AtanDown ^ 2) = (q11EdgeS003G003082P03AtanDown * q11EdgeS003G003082P03AtanDown) := pow_two q11EdgeS003G003082P03AtanDown
  have hBridge10 : (q11EdgeS003G003082P03AtanDown ^ 2) = N3.frac (70997539751130311089) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5040650650713328675443564178657916365921 : Int) * (70997539751130311089 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (357873794945580421815895637817897061426471962865785087997969 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082P03AtanP2 * (q11EdgeS003G003082P03AtanDown ^ 2)) = N3.frac (357873794945580421815895637817897061426471962865785087997969) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (357873794945580421815895637817897061426471962865785087997969 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (357873794945580421815895637817897061426471962865785087997969 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082P03AtanP2 * (q11EdgeS003G003082P03AtanDown ^ 2)) = q11EdgeS003G003082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P03AtanDown ^ 2) 2 q11EdgeS003G003082P03AtanP2 q11EdgeS003G003082P03AtanP3 q11EdgeS003G003082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_dc7355062fcef830 : q11EdgeS003G003082P03AtanP4 = N3.frac (25408158982536703803585319430147554235926431697014956117867845100422695170178241) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS003G003082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P03AtanP4_exact : (q11EdgeS003G003082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G003082P03AtanP4 := by
  have hBridge1 : q11EdgeS003G003082P03AtanP4 = N3.frac (25408158982536703803585319430147554235926431697014956117867845100422695170178241) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_dc7355062fcef830
  have hBridge2 : q11EdgeS003G003082P03AtanP3 = N3.frac (357873794945580421815895637817897061426471962865785087997969) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_406e1f5bca0878ec
  have hBridge3 : q11EdgeS003G003082P03AtanDown = N3.frac (8426003783) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8426003783 : Int) * (8426003783 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (70997539751130311089 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G003082P03AtanDown * q11EdgeS003G003082P03AtanDown) = N3.frac (70997539751130311089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P03AtanDown ^ 2) = (q11EdgeS003G003082P03AtanDown * q11EdgeS003G003082P03AtanDown) := pow_two q11EdgeS003G003082P03AtanDown
  have hBridge10 : (q11EdgeS003G003082P03AtanDown ^ 2) = N3.frac (70997539751130311089) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (357873794945580421815895637817897061426471962865785087997969 : Int) * (70997539751130311089 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (25408158982536703803585319430147554235926431697014956117867845100422695170178241 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082P03AtanP3 * (q11EdgeS003G003082P03AtanDown ^ 2)) = N3.frac (25408158982536703803585319430147554235926431697014956117867845100422695170178241) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25408158982536703803585319430147554235926431697014956117867845100422695170178241 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (25408158982536703803585319430147554235926431697014956117867845100422695170178241 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082P03AtanP3 * (q11EdgeS003G003082P03AtanDown ^ 2)) = q11EdgeS003G003082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P03AtanDown ^ 2) 3 q11EdgeS003G003082P03AtanP3 q11EdgeS003G003082P03AtanP4 q11EdgeS003G003082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3c572c230b2983d7 : q11EdgeS003G003082P03AtanP5 = N3.frac (1803916777365688307978061102417049294739970653943575871258165110862977458500404770920698957908814449) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS003G003082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P03AtanP5_exact : (q11EdgeS003G003082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G003082P03AtanP5 := by
  have hBridge1 : q11EdgeS003G003082P03AtanP5 = N3.frac (1803916777365688307978061102417049294739970653943575871258165110862977458500404770920698957908814449) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_3c572c230b2983d7
  have hBridge2 : q11EdgeS003G003082P03AtanP4 = N3.frac (25408158982536703803585319430147554235926431697014956117867845100422695170178241) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_dc7355062fcef830
  have hBridge3 : q11EdgeS003G003082P03AtanDown = N3.frac (8426003783) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8426003783 : Int) * (8426003783 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (70997539751130311089 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G003082P03AtanDown * q11EdgeS003G003082P03AtanDown) = N3.frac (70997539751130311089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P03AtanDown ^ 2) = (q11EdgeS003G003082P03AtanDown * q11EdgeS003G003082P03AtanDown) := pow_two q11EdgeS003G003082P03AtanDown
  have hBridge10 : (q11EdgeS003G003082P03AtanDown ^ 2) = N3.frac (70997539751130311089) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25408158982536703803585319430147554235926431697014956117867845100422695170178241 : Int) * (70997539751130311089 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (1803916777365688307978061102417049294739970653943575871258165110862977458500404770920698957908814449 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082P03AtanP4 * (q11EdgeS003G003082P03AtanDown ^ 2)) = N3.frac (1803916777365688307978061102417049294739970653943575871258165110862977458500404770920698957908814449) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1803916777365688307978061102417049294739970653943575871258165110862977458500404770920698957908814449 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (1803916777365688307978061102417049294739970653943575871258165110862977458500404770920698957908814449 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082P03AtanP4 * (q11EdgeS003G003082P03AtanDown ^ 2)) = q11EdgeS003G003082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P03AtanDown ^ 2) 4 q11EdgeS003G003082P03AtanP4 q11EdgeS003G003082P03AtanP5 q11EdgeS003G003082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e71c387b2c063788 : q11EdgeS003G003082P03AtanP6 = N3.frac (128073653108751343068872216949408528013792087937696740378479465358153339319837800895432013185474801490006924972548124961) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS003G003082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P03AtanP6_exact : (q11EdgeS003G003082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G003082P03AtanP6 := by
  have hBridge1 : q11EdgeS003G003082P03AtanP6 = N3.frac (128073653108751343068872216949408528013792087937696740378479465358153339319837800895432013185474801490006924972548124961) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_e71c387b2c063788
  have hBridge2 : q11EdgeS003G003082P03AtanP5 = N3.frac (1803916777365688307978061102417049294739970653943575871258165110862977458500404770920698957908814449) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_3c572c230b2983d7
  have hBridge3 : q11EdgeS003G003082P03AtanDown = N3.frac (8426003783) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8426003783 : Int) * (8426003783 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (70997539751130311089 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G003082P03AtanDown * q11EdgeS003G003082P03AtanDown) = N3.frac (70997539751130311089) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P03AtanDown ^ 2) = (q11EdgeS003G003082P03AtanDown * q11EdgeS003G003082P03AtanDown) := pow_two q11EdgeS003G003082P03AtanDown
  have hBridge10 : (q11EdgeS003G003082P03AtanDown ^ 2) = N3.frac (70997539751130311089) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1803916777365688307978061102417049294739970653943575871258165110862977458500404770920698957908814449 : Int) * (70997539751130311089 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (128073653108751343068872216949408528013792087937696740378479465358153339319837800895432013185474801490006924972548124961 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082P03AtanP5 * (q11EdgeS003G003082P03AtanDown ^ 2)) = N3.frac (128073653108751343068872216949408528013792087937696740378479465358153339319837800895432013185474801490006924972548124961) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (128073653108751343068872216949408528013792087937696740378479465358153339319837800895432013185474801490006924972548124961 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (128073653108751343068872216949408528013792087937696740378479465358153339319837800895432013185474801490006924972548124961 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082P03AtanP5 * (q11EdgeS003G003082P03AtanDown ^ 2)) = q11EdgeS003G003082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P03AtanDown ^ 2) 5 q11EdgeS003G003082P03AtanP5 q11EdgeS003G003082P03AtanP6 q11EdgeS003G003082P03AtanP5_exact hBridge19
def q11EdgeS003G003082P03AtanSeries : QI := ⟨((4188552641034165991099390695175917754226827752328706827763299574801042519101719766466628806499574770797865313491896973923128813733595105514613537 : Rat) / (45045 * 2 ^ 468)), ((4188552641072868220855495713406180382495855092612261152889705303929140431489302799854085947231062467327109963062727609336116091274305773850727647 : Rat) / (45045 * 2 ^ 468))⟩
def q11EdgeS003G003082P03AtanShifted : QI := ⟨((4188552641034165991099390695175917754226827752328706827763299574801042519101719766466628806499574770797865313491896973923128813733595105514613537 : Rat) / (45045 * 2 ^ 468)), ((4188552641072868220855495713406180382495855092612261152889705303929140431489302799854085947231062467327109963062727609336116091274305773850727647 : Rat) / (45045 * 2 ^ 468))⟩
def q11EdgeS003G003082P03AtanPositive : QI := ⟨((948681280970576130410155122552967603964714714153114950428348364625076408028588359164208329062565454414207632691484074995746530549366800367919474413183586711517 : Rat) / (859165191650390625 * 2 ^ 468)), ((948681280971314316863550189205023783326611565355036672334423552971238879839837250829746397915473690001272657117246767750164504629179536172026284845494583773219 : Rat) / (859165191650390625 * 2 ^ 468))⟩
def q11EdgeS003G003082P03AtanValue : QI := ⟨((199120294769 : Rat) / 137438953472), ((796481179077 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_c1da21eefdcd0682 : q11EdgeS003G003082P03AtanSeries.lo = N3.frac (4188552641034165991099390695175917754226827752328706827763299574801042519101719766466628806499574770797865313491896973923128813733595105514613537) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G003082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f7fc142ebac9ebf5 : q11EdgeS003G003082P03AtanSeries.hi = N3.frac (4188552641072868220855495713406180382495855092612261152889705303929140431489302799854085947231062467327109963062727609336116091274305773850727647) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G003082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P03AtanSeries_exact : atser q11EdgeS003G003082P03AtanRatio = q11EdgeS003G003082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G003082P03AtanRatio q11EdgeS003G003082P03AtanDown q11EdgeS003G003082P03AtanUp q11EdgeS003G003082P03AtanH0 q11EdgeS003G003082P03AtanP6 q11EdgeS003G003082P03AtanSeries
    q11EdgeS003G003082P03AtanDown_exact q11EdgeS003G003082P03AtanUp_exact q11EdgeS003G003082P03AtanH0_exact q11EdgeS003G003082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082P03AtanDown = N3.frac (8426003783) (68719476736) := rfl
  have hBridge5 : q11EdgeS003G003082P03AtanUp = N3.frac (134816060529) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G003082P03AtanH0 = N3.frac (8097282439434506786315808781185074409351255848750394123883514790926939545645659706351543730541727822190094960373) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_8d8261ac0f6e9523
  have hBridge7 : q11EdgeS003G003082P03AtanP6 = N3.frac (128073653108751343068872216949408528013792087937696740378479465358153339319837800895432013185474801490006924972548124961) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_e71c387b2c063788
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt10 : (0 : Int) * 68719476736 ≤ (8426003783 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8426003783 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G003082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (8426003783 : Int) * (8097282439434506786315808781185074409351255848750394123883514790926939545645659706351543730541727822190094960373 : Int) * (((3465 * 2 ^ 396 : Nat) : Int) : Int) = (68227732466694622562236177422970056196330172357371696710583466279686846688222629863248776601434531269130091481232133091059 : Int) * 68719476736 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G003082P03AtanDown * q11EdgeS003G003082P03AtanH0) = N3.frac (68227732466694622562236177422970056196330172357371696710583466279686846688222629863248776601434531269130091481232133091059) (((3465 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (8426003783 : Int) * (128073653108751343068872216949408528013792087937696740378479465358153339319837800895432013185474801490006924972548124961 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1079149085596968527104648129559312976656673609138501402735836826895617487003035957291310930520116558005972386514887672070942727463 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G003082P03AtanDown * q11EdgeS003G003082P03AtanP6) = N3.frac (1079149085596968527104648129559312976656673609138501402735836826895617487003035957291310930520116558005972386514887672070942727463) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1079149085596968527104648129559312976656673609138501402735836826895617487003035957291310930520116558005972386514887672070942727463 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (1079149085596968527104648129559312976656673609138501402735836826895617487003035957291310930520116558005972386514887672070942727463 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G003082P03AtanDown * q11EdgeS003G003082P03AtanP6) / (13 : Rat)) = N3.frac (1079149085596968527104648129559312976656673609138501402735836826895617487003035957291310930520116558005972386514887672070942727463) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((68227732466694622562236177422970056196330172357371696710583466279686846688222629863248776601434531269130091481232133091059 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (1079149085596968527104648129559312976656673609138501402735836826895617487003035957291310930520116558005972386514887672070942727463 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (4188552641034165991099390695175917754226827752328706827763299574801042519101719766466628806499574770797865313491896973923128813733595105514613537 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G003082P03AtanDown * q11EdgeS003G003082P03AtanH0) - ((q11EdgeS003G003082P03AtanDown * q11EdgeS003G003082P03AtanP6) / (13 : Rat))) = N3.frac (4188552641034165991099390695175917754226827752328706827763299574801042519101719766466628806499574770797865313491896973923128813733595105514613537) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((68227732466694622562236177422970056196330172357371696710583466279686846688222629863248776601434531269130091481232133091059 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (1079149085596968527104648129559312976656673609138501402735836826895617487003035957291310930520116558005972386514887672070942727463 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (4188552641041644494262577687068752965764673791256937575874629389522001868312106395651559845683603555546369721238878362561676985301046738615932127 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G003082P03AtanDown * q11EdgeS003G003082P03AtanH0) + ((q11EdgeS003G003082P03AtanDown * q11EdgeS003G003082P03AtanP6) / (13 : Rat))) = N3.frac (4188552641041644494262577687068752965764673791256937575874629389522001868312106395651559845683603555546369721238878362561676985301046738615932127) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((134816060529 : Int) * 68719476736 - (8426003783 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge43 : (q11EdgeS003G003082P03AtanUp - q11EdgeS003G003082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((4188552641041644494262577687068752965764673791256937575874629389522001868312106395651559845683603555546369721238878362561676985301046738615932127 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 468 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (4188552641072868220855495713406180382495855092612261152889705303929140431489302799854085947231062467327109963062727609336116091274305773850727647 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G003082P03AtanDown * q11EdgeS003G003082P03AtanH0) + ((q11EdgeS003G003082P03AtanDown * q11EdgeS003G003082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G003082P03AtanUp - q11EdgeS003G003082P03AtanDown)) = N3.frac (4188552641072868220855495713406180382495855092612261152889705303929140431489302799854085947231062467327109963062727609336116091274305773850727647) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G003082P03AtanSeries.lo = N3.frac (4188552641034165991099390695175917754226827752328706827763299574801042519101719766466628806499574770797865313491896973923128813733595105514613537) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c1da21eefdcd0682
  have hBridge52 : q11EdgeS003G003082P03AtanSeries.hi = N3.frac (4188552641072868220855495713406180382495855092612261152889705303929140431489302799854085947231062467327109963062727609336116091274305773850727647) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f7fc142ebac9ebf5
  have hInt53 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (4188552641034165991099390695175917754226827752328706827763299574801042519101719766466628806499574770797865313491896973923128813733595105514613537 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (4188552641034165991099390695175917754226827752328706827763299574801042519101719766466628806499574770797865313491896973923128813733595105514613537 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G003082P03AtanDown * q11EdgeS003G003082P03AtanH0) - ((q11EdgeS003G003082P03AtanDown * q11EdgeS003G003082P03AtanP6) / (13 : Rat))) = q11EdgeS003G003082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (4188552641072868220855495713406180382495855092612261152889705303929140431489302799854085947231062467327109963062727609336116091274305773850727647 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (4188552641072868220855495713406180382495855092612261152889705303929140431489302799854085947231062467327109963062727609336116091274305773850727647 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G003082P03AtanDown * q11EdgeS003G003082P03AtanH0) + ((q11EdgeS003G003082P03AtanDown * q11EdgeS003G003082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G003082P03AtanUp - q11EdgeS003G003082P03AtanDown)) = q11EdgeS003G003082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_17785c9773ae67cb : q11EdgeS003G003082P03AtanShifted.lo = N3.frac (4188552641034165991099390695175917754226827752328706827763299574801042519101719766466628806499574770797865313491896973923128813733595105514613537) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G003082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_330cc2dcf5d5a851 : q11EdgeS003G003082P03AtanShifted.hi = N3.frac (4188552641072868220855495713406180382495855092612261152889705303929140431489302799854085947231062467327109963062727609336116091274305773850727647) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G003082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P03AtanShifted_exact : atanS q11EdgeS003G003082P03AtanReduced = q11EdgeS003G003082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G003082P03AtanReduced q11EdgeS003G003082P03AtanRatio q11EdgeS003G003082P03AtanIndex q11EdgeS003G003082P03AtanSeries q11EdgeS003G003082P03AtanShifted
    q11EdgeS003G003082P03AtanIndex_exact q11EdgeS003G003082P03AtanRatio_exact q11EdgeS003G003082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082P03AtanSeries.lo = N3.frac (4188552641034165991099390695175917754226827752328706827763299574801042519101719766466628806499574770797865313491896973923128813733595105514613537) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c1da21eefdcd0682
  have hBridge5 : q11EdgeS003G003082P03AtanSeries.hi = N3.frac (4188552641072868220855495713406180382495855092612261152889705303929140431489302799854085947231062467327109963062727609336116091274305773850727647) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f7fc142ebac9ebf5
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) + (4188552641034165991099390695175917754226827752328706827763299574801042519101719766466628806499574770797865313491896973923128813733595105514613537 : Int) * 1) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (4188552641034165991099390695175917754226827752328706827763299574801042519101719766466628806499574770797865313491896973923128813733595105514613537 : Int) * 1 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G003082P03AtanSeries.lo) = N3.frac (4188552641034165991099390695175917754226827752328706827763299574801042519101719766466628806499574770797865313491896973923128813733595105514613537) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) + (4188552641072868220855495713406180382495855092612261152889705303929140431489302799854085947231062467327109963062727609336116091274305773850727647 : Int) * 1) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (4188552641072868220855495713406180382495855092612261152889705303929140431489302799854085947231062467327109963062727609336116091274305773850727647 : Int) * 1 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G003082P03AtanSeries.hi) = N3.frac (4188552641072868220855495713406180382495855092612261152889705303929140431489302799854085947231062467327109963062727609336116091274305773850727647) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G003082P03AtanShifted.lo = N3.frac (4188552641034165991099390695175917754226827752328706827763299574801042519101719766466628806499574770797865313491896973923128813733595105514613537) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_17785c9773ae67cb
  have hBridge17 : q11EdgeS003G003082P03AtanShifted.hi = N3.frac (4188552641072868220855495713406180382495855092612261152889705303929140431489302799854085947231062467327109963062727609336116091274305773850727647) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_330cc2dcf5d5a851
  have hInt18 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (4188552641034165991099390695175917754226827752328706827763299574801042519101719766466628806499574770797865313491896973923128813733595105514613537 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (4188552641034165991099390695175917754226827752328706827763299574801042519101719766466628806499574770797865313491896973923128813733595105514613537 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G003082P03AtanSeries.lo) = q11EdgeS003G003082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (4188552641072868220855495713406180382495855092612261152889705303929140431489302799854085947231062467327109963062727609336116091274305773850727647 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (4188552641072868220855495713406180382495855092612261152889705303929140431489302799854085947231062467327109963062727609336116091274305773850727647 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G003082P03AtanSeries.hi) = q11EdgeS003G003082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G003082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_4fa9ddd6ce5febfe : q11EdgeS003G003082P03AtanPositive.lo = N3.frac (948681280970576130410155122552967603964714714153114950428348364625076408028588359164208329062565454414207632691484074995746530549366800367919474413183586711517) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G003082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6990d0bf5d0a7a43 : q11EdgeS003G003082P03AtanPositive.hi = N3.frac (948681280971314316863550189205023783326611565355036672334423552971238879839837250829746397915473690001272657117246767750164504629179536172026284845494583773219) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G003082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P03AtanPositive_exact : atanP q11EdgeS003G003082P03AtanMagnitude = q11EdgeS003G003082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G003082P03AtanMagnitude q11EdgeS003G003082P03AtanReduced q11EdgeS003G003082P03AtanShifted q11EdgeS003G003082P03AtanPositive
    q11EdgeS003G003082P03AtanReduced_exact q11EdgeS003G003082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082P03AtanMagnitude = N3.frac (46208403522490397237) (5665819959375000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5665819959375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5665819959374999999 rfl
  have hInt7 : (1 : Int) * 5665819959375000000 < (46208403522490397237 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40542583563115397236 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G003082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G003082P03AtanShifted.lo = N3.frac (4188552641034165991099390695175917754226827752328706827763299574801042519101719766466628806499574770797865313491896973923128813733595105514613537) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_17785c9773ae67cb
  have hBridge24 : q11EdgeS003G003082P03AtanShifted.hi = N3.frac (4188552641072868220855495713406180382495855092612261152889705303929140431489302799854085947231062467327109963062727609336116091274305773850727647) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_330cc2dcf5d5a851
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) - (4188552641072868220855495713406180382495855092612261152889705303929140431489302799854085947231062467327109963062727609336116091274305773850727647 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) = (948681280970576130410155122552967603964714714153114950428348364625076408028588359164208329062565454414207632691484074995746530549366800367919474413183586711517 : Int) * 100000000000000000000 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G003082P03AtanShifted.hi) = N3.frac (948681280970576130410155122552967603964714714153114950428348364625076408028588359164208329062565454414207632691484074995746530549366800367919474413183586711517) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) - (4188552641034165991099390695175917754226827752328706827763299574801042519101719766466628806499574770797865313491896973923128813733595105514613537 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) = (948681280971314316863550189205023783326611565355036672334423552971238879839837250829746397915473690001272657117246767750164504629179536172026284845494583773219 : Int) * 200000000000000000000 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G003082P03AtanShifted.lo) = N3.frac (948681280971314316863550189205023783326611565355036672334423552971238879839837250829746397915473690001272657117246767750164504629179536172026284845494583773219) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G003082P03AtanPositive.lo = N3.frac (948681280970576130410155122552967603964714714153114950428348364625076408028588359164208329062565454414207632691484074995746530549366800367919474413183586711517) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_4fa9ddd6ce5febfe
  have hBridge46 : q11EdgeS003G003082P03AtanPositive.hi = N3.frac (948681280971314316863550189205023783326611565355036672334423552971238879839837250829746397915473690001272657117246767750164504629179536172026284845494583773219) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6990d0bf5d0a7a43
  have hInt47 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (948681280970576130410155122552967603964714714153114950428348364625076408028588359164208329062565454414207632691484074995746530549366800367919474413183586711517 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) = (948681280970576130410155122552967603964714714153114950428348364625076408028588359164208329062565454414207632691484074995746530549366800367919474413183586711517 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G003082P03AtanShifted.hi) = q11EdgeS003G003082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (948681280971314316863550189205023783326611565355036672334423552971238879839837250829746397915473690001272657117246767750164504629179536172026284845494583773219 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) = (948681280971314316863550189205023783326611565355036672334423552971238879839837250829746397915473690001272657117246767750164504629179536172026284845494583773219 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G003082P03AtanShifted.lo) = q11EdgeS003G003082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G003082P03AtanValue_exact : atanI q11EdgeS003G003082P03AtanArgument = q11EdgeS003G003082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G003082P03AtanArgument q11EdgeS003G003082P03AtanMagnitude q11EdgeS003G003082P03AtanPositive q11EdgeS003G003082P03AtanValue
    q11EdgeS003G003082P03AtanMagnitude_exact q11EdgeS003G003082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082P03AtanArgument = N3.frac (46208403522490397237) (5665819959375000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5665819959375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5665819959374999999 rfl
  have hInt7 : (0 : Int) * 5665819959375000000 ≤ (46208403522490397237 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46208403522490397237 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G003082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G003082P03AtanPositive.lo = N3.frac (948681280970576130410155122552967603964714714153114950428348364625076408028588359164208329062565454414207632691484074995746530549366800367919474413183586711517) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_4fa9ddd6ce5febfe
  have hBridge10 : q11EdgeS003G003082P03AtanPositive.hi = N3.frac (948681280971314316863550189205023783326611565355036672334423552971238879839837250829746397915473690001272657117246767750164504629179536172026284845494583773219) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6990d0bf5d0a7a43
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1592962358152 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) ≤ (948681280970576130410155122552967603964714714153114950428348364625076408028588359164208329062565454414207632691484074995746530549366800367919474413183586711517 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 44670359959911290683368703175392586927319154156038896041611980718717504363035396506334097781043438200446157537230308115764958294127413589067819506099596296192 rfl
  have hInt13 : (948681280970576130410155122552967603964714714153114950428348364625076408028588359164208329062565454414207632691484074995746530549366800367919474413183586711517 : Int) * 1099511627776 < ((1592962358152 : Int)+1) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 610138646758000957012517115350910698071876347687165944465982539723120430298324792618231419806986158013244798177854891584556364313091530001332180493900403703807 rfl
  have hBridge14 : (rdn q11EdgeS003G003082P03AtanPositive.lo) = N3.frac (1592962358152) 1099511627776 := root129_rdn_cert (1592962358152 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1592962358154 : Int)-1) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) < (948681280971314316863550189205023783326611565355036672334423552971238879839837250829746397915473690001272657117246767750164504629179536172026284845494583773219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 201505942216601139197787272247713157961938164594361777468902204426863472353317054738467802082969818714293182525212804382520520916223874196390464283618725330943 rfl
  have hInt17 : (948681280971314316863550189205023783326611565355036672334423552971238879839837250829746397915473690001272657117246767750164504629179536172026284845494583773219 : Int) * 1099511627776 ≤ (1592962358154 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 453303064501311108498098546278590127037257337248843063038692316014974462308043134386097715505059777499397773189872395317800801690995069394009535716381274669056 rfl
  have hBridge18 : (rup q11EdgeS003G003082P03AtanPositive.hi) = N3.frac (1592962358154) 1099511627776 := root129_rup_cert (1592962358154 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G003082P03AtanValue.lo = N3.frac (199120294769) (137438953472) := rfl
  have hBridge20 : q11EdgeS003G003082P03AtanValue.hi = N3.frac (796481179077) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1592962358152 : Int) * 137438953472 = (199120294769 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G003082P03AtanPositive.lo) = q11EdgeS003G003082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1592962358154 : Int) * 549755813888 = (796481179077 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G003082P03AtanPositive.hi) = q11EdgeS003G003082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G003082P03 : EV := ⟨⟨((-60523670591 : Rat) / 137438953472), ((-484189364721 : Rat) / 1099511627776)⟩, ⟨((628853701737 : Rat) / 1099511627776), ((1257707403481 : Rat) / 2199023255552)⟩, ⟨((199120294769 : Rat) / 137438953472), ((796481179077 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G003082P03AtU_exact : edge q11EdgeS003G003082P03U q11EdgeS003G003082Y = q11EdgeS003G003082P03 := by
  refine q11Edge082_exact q11EdgeS003G003082P03U q11EdgeS003G003082Y q11EdgeS003G003082P03LogArgument q11EdgeS003G003082P03AtanArgument q11EdgeS003G003082P03LogValue q11EdgeS003G003082P03AtanValue q11EdgeS003G003082P03
    q11EdgeS003G003082P03LogArgument_exact q11EdgeS003G003082P03AtanArgument_exact q11EdgeS003G003082P03LogValue_exact q11EdgeS003G003082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082P03U = N3.frac (138625210567471191711) (78830191476430351250) := rfl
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
  have hInt17 : 0 < (78830191476430351250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78830191476430351249 rfl
  have hInt18 : (0 : Int) * 78830191476430351250 ≤ (138625210567471191711 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 138625210567471191711 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G003082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (63064153181144281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63064153181144280 rfl
  have hInt22 : (0 : Int) * 63064153181144281 ≤ (13597967902500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13597967902500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G003082P03LogValue.lo = N3.frac (628853701737) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G003082P03LogValue.hi = N3.frac (1257707403481) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (628853701737 : Int) * (1099511627776 : Int) = (628853701737 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P03LogValue.lo) = N3.frac (628853701737) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1257707403481 : Int) * (2199023255552 : Int) = (1257707403481 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P03LogValue.hi) = N3.frac (1257707403481) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G003082P03AtanValue.lo = N3.frac (199120294769) (137438953472) := rfl
  have hBridge37 : q11EdgeS003G003082P03AtanValue.hi = N3.frac (796481179077) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((628853701737 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-470657926039 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P03LogValue.lo) - (1 : Rat)) = N3.frac (-470657926039) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78830191476430351250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (86674712148143696240778936320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (138625210567471191711 : Int) * (-470657926039 : Int) * (86674712148143696240778936320000 : Int) = (-65245054102405657367579027862729 : Int) * 78830191476430351250 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G003082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P03LogValue.lo) - (1 : Rat))) = N3.frac (-65245054102405657367579027862729) (86674712148143696240778936320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (63064153181144281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (270858475462949050752434176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (13597967902500000 : Int) * (199120294769 : Int) * (270858475462949050752434176 : Int) = (84613480531412520375703125 : Int) * 63064153181144281 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS003G003082Y * q11EdgeS003G003082P03AtanValue.lo) = N3.frac (84613480531412520375703125) (270858475462949050752434176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (86674712148143696240778936320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (270858475462949050752434176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (86674712148143696240778936320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-65245054102405657367579027862729 : Int) * 270858475462949050752434176 + (84613480531412520375703125 : Int) * 86674712148143696240778936320000) * (86674712148143696240778936320000 : Int) = (-38168740332353650847354027862729 : Int) * 86674712148143696240778936320000 * 270858475462949050752434176 := rfl
  have hBridge57 : ((q11EdgeS003G003082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082P03AtanValue.lo)) = N3.frac (-38168740332353650847354027862729) (86674712148143696240778936320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1257707403481 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-941315852071 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P03LogValue.hi) - (1 : Rat)) = N3.frac (-941315852071) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78830191476430351250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (173349424296287392481557872640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (138625210567471191711 : Int) * (-941315852071 : Int) * (173349424296287392481557872640000 : Int) = (-130490108203840938261185757383481 : Int) * 78830191476430351250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G003082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P03LogValue.hi) - (1 : Rat))) = N3.frac (-130490108203840938261185757383481) (173349424296287392481557872640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (63064153181144281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1083433901851796203009736704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (13597967902500000 : Int) * (796481179077 : Int) * (1083433901851796203009736704 : Int) = (338453922126075017999765625 : Int) * 63064153181144281 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G003082Y * q11EdgeS003G003082P03AtanValue.hi) = N3.frac (338453922126075017999765625) (1083433901851796203009736704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (173349424296287392481557872640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1083433901851796203009736704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (173349424296287392481557872640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-130490108203840938261185757383481 : Int) * 1083433901851796203009736704 + (338453922126075017999765625 : Int) * 173349424296287392481557872640000) * (173349424296287392481557872640000 : Int) = (-76337480663668935381223257383481 : Int) * 173349424296287392481557872640000 * 1083433901851796203009736704 := rfl
  have hBridge77 : ((q11EdgeS003G003082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082P03AtanValue.hi)) = N3.frac (-76337480663668935381223257383481) (173349424296287392481557872640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (86674712148143696240778936320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-484189364728 : Int) * 86674712148143696240778936320000 ≤ (-38168740332353650847354027862729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6334626809966026765145049399296 rfl
  have hInt80 : (-38168740332353650847354027862729 : Int) * 1099511627776 < ((-484189364728 : Int)+1) * 86674712148143696240778936320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80340085338177669475633886920703 rfl
  have hBridge81 : (rdn ((q11EdgeS003G003082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082P03AtanValue.lo))) = N3.frac (-484189364728) 1099511627776 := root129_rdn_cert (-484189364728 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (173349424296287392481557872640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-484189364721 : Int)-1) * 173349424296287392481557872640000 < (-76337480663668935381223257383481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 114268543409642622659180042911743 rfl
  have hInt84 : (-76337480663668935381223257383481 : Int) * 1099511627776 ≤ (-484189364721 : Int) * 173349424296287392481557872640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59080880886644769822377829728256 rfl
  have hBridge85 : (rup ((q11EdgeS003G003082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082P03AtanValue.hi))) = N3.frac (-484189364721) 1099511627776 := root129_rup_cert (-484189364721 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G003082P03.g.lo = N3.frac (-60523670591) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-484189364728 : Int) * 137438953472 = (-60523670591 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G003082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082P03AtanValue.lo))) = q11EdgeS003G003082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G003082P03.g.hi = N3.frac (-484189364721) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-484189364721 : Int) * 1099511627776 = (-484189364721 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G003082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082P03AtanValue.hi))) = q11EdgeS003G003082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G003082P03.l.lo = N3.frac (628853701737) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (628853701737 : Int) * 1099511627776 = (628853701737 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P03LogValue.lo) = q11EdgeS003G003082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G003082P03.l.hi = N3.frac (1257707403481) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1257707403481 : Int) * 2199023255552 = (1257707403481 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P03LogValue.hi) = q11EdgeS003G003082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G003082P03.a.lo = N3.frac (199120294769) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (199120294769 : Int) * 137438953472 = (199120294769 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS003G003082P03AtanValue.lo = q11EdgeS003G003082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G003082P03.a.hi = N3.frac (796481179077) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (796481179077 : Int) * 549755813888 = (796481179077 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G003082P03AtanValue.hi = q11EdgeS003G003082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G003082P03_exact : edge (q11EdgeS003G003082X - pinnedEdge 3) q11EdgeS003G003082Y = q11EdgeS003G003082P03 := by
  rw [q11EdgeS003G003082P03U_exact]
  exact q11EdgeS003G003082P03AtU_exact

end Li2Lean.P0.Q11Data
end
