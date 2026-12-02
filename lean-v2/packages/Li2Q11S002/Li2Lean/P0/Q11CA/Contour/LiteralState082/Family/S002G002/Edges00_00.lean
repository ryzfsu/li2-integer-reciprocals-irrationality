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
def q11EdgeS002G002082P00U : Rat := ((430958667117525674919 : Rat) / 200802930740815405000)
def q11EdgeS002G002082P00LogArgument : Rat := ((186567502583296318488647430211166465656561 : Rat) / 40321816994100708375080764285314025000000)
def q11EdgeS002G002082P00AtanArgument : Rat := ((430958667117525674919 : Rat) / 29019473110000000000)
theorem q11EdgeS002G002082P00U_exact : q11EdgeS002G002082X - pinnedEdge 0 = q11EdgeS002G002082P00U := by
  have hBridge1 : q11EdgeS002G002082X = N3.frac (481159399802729526169) (200802930740815405000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481159399802729526169 : Int) * 32 - (8 : Int) * 200802930740815405000) * (200802930740815405000 : Int) = (430958667117525674919 : Int) * 200802930740815405000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G002082X - pinnedEdge 0) = N3.frac (430958667117525674919) (200802930740815405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G002082P00U = N3.frac (430958667117525674919) (200802930740815405000) := rfl
  have hInt9 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (430958667117525674919 : Int) * 200802930740815405000 = (430958667117525674919 : Int) * 200802930740815405000 := rfl
  have hBridge12 : (q11EdgeS002G002082X - pinnedEdge 0) = q11EdgeS002G002082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G002082P00LogArgument_exact : q11EdgeS002G002082P00U ^ 2 + q11EdgeS002G002082Y ^ 2 = q11EdgeS002G002082P00LogArgument := by
  have hBridge1 : q11EdgeS002G002082P00U = N3.frac (430958667117525674919) (200802930740815405000) := rfl
  have hInt2 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (430958667117525674919 : Int) * (430958667117525674919 : Int) * (40321816994100708375080764285314025000000 : Int) = (185725372763714305416547430211166465656561 : Int) * 200802930740815405000 * 200802930740815405000 := rfl
  have hBridge6 : (q11EdgeS002G002082P00U * q11EdgeS002G002082P00U) = N3.frac (185725372763714305416547430211166465656561) (40321816994100708375080764285314025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P00U ^ 2) = (q11EdgeS002G002082P00U * q11EdgeS002G002082P00U) := pow_two q11EdgeS002G002082P00U
  have hBridge8 : (q11EdgeS002G002082P00U ^ 2) = N3.frac (185725372763714305416547430211166465656561) (40321816994100708375080764285314025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((185725372763714305416547430211166465656561 : Int) * 1612872679764028335003230571412561 + (33685192783280522884000000000000 : Int) * 40321816994100708375080764285314025000000) * (40321816994100708375080764285314025000000 : Int) = (186567502583296318488647430211166465656561 : Int) * 40321816994100708375080764285314025000000 * 1612872679764028335003230571412561 := rfl
  have hBridge21 : ((q11EdgeS002G002082P00U ^ 2) + (q11EdgeS002G002082Y ^ 2)) = N3.frac (186567502583296318488647430211166465656561) (40321816994100708375080764285314025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G002082P00LogArgument = N3.frac (186567502583296318488647430211166465656561) (40321816994100708375080764285314025000000) := rfl
  have hInt23 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (186567502583296318488647430211166465656561 : Int) * 40321816994100708375080764285314025000000 = (186567502583296318488647430211166465656561 : Int) * 40321816994100708375080764285314025000000 := rfl
  have hBridge26 : ((q11EdgeS002G002082P00U ^ 2) + (q11EdgeS002G002082Y ^ 2)) = q11EdgeS002G002082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G002082P00AtanArgument_exact : q11EdgeS002G002082P00U / q11EdgeS002G002082Y = q11EdgeS002G002082P00AtanArgument := by
  have hBridge1 : q11EdgeS002G002082P00U = N3.frac (430958667117525674919) (200802930740815405000) := rfl
  have hBridge2 : q11EdgeS002G002082Y = N3.frac (5803894622000000) (40160586148163081) := rfl
  have hInt3 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40160586148163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29019473110000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5803894622000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (430958667117525674919 : Int) * 40160586148163081 * (29019473110000000000 : Int) = (430958667117525674919 : Int) * 200802930740815405000 * (5803894622000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G002082P00U / q11EdgeS002G002082Y) = N3.frac (430958667117525674919) (29019473110000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G002082P00AtanArgument = N3.frac (430958667117525674919) (29019473110000000000) := rfl
  have hInt10 : (29019473110000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29019473110000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (430958667117525674919 : Int) * 29019473110000000000 = (430958667117525674919 : Int) * 29019473110000000000 := rfl
  have hBridge13 : (q11EdgeS002G002082P00U / q11EdgeS002G002082Y) = q11EdgeS002G002082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G002082P00LogK : Int := 2
def q11EdgeS002G002082P00LogDown : Rat := ((1271849545405 : Rat) / 1099511627776)
def q11EdgeS002G002082P00LogUp : Rat := ((635924772703 : Rat) / 549755813888)
def q11EdgeS002G002082P00LogY : Rat := ((172337917629 : Rat) / 2371361173181)
theorem q11EdgeS002G002082P00LogK_exact : logRed q11EdgeS002G002082P00LogArgument = q11EdgeS002G002082P00LogK := by
  have hBridge1 : q11EdgeS002G002082P00LogArgument = N3.frac (186567502583296318488647430211166465656561) (40321816994100708375080764285314025000000) := rfl
  have hInt2 : (40321816994100708375080764285314025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (18014421994024014819490426112280157321041 : Int) * 186567502583296318488647430211166465656561 + (-83352040469763140782114046813933209500917 : Int) * 40321816994100708375080764285314025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G002082P00LogArgument.num = (186567502583296318488647430211166465656561 : Int) ∧ q11EdgeS002G002082P00LogArgument.den = (40321816994100708375080764285314025000000 : Nat) := N3.canonical hInt2 (18014421994024014819490426112280157321041) (-83352040469763140782114046813933209500917) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 186567502583296318488647430211166465656561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (186567502583296318488647430211166465656561 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 186567502583296318488647430211166465656561 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40321816994100708375080764285314025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40321816994100708375080764285314025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40321816994100708375080764285314025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (322574535952805667000646114282512200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (186567502583296318488647430211166465656561 : Int) * 1 * (322574535952805667000646114282512200000000 : Int) = (186567502583296318488647430211166465656561 : Int) * 40321816994100708375080764285314025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS002G002082P00LogArgument / pow2z (3 : Int)) = N3.frac (186567502583296318488647430211166465656561) (322574535952805667000646114282512200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (322574535952805667000646114282512200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 322574535952805667000646114282512199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (186567502583296318488647430211166465656561 : Int) * 3 ≤ (4 : Int) * 322574535952805667000646114282512200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 730595636061333712536642166496549403030317 rfl
  have hBridge42 : (q11EdgeS002G002082P00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (322574535952805667000646114282512200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 322574535952805667000646114282512199999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (186567502583296318488647430211166465656561 : Int) * 3 < (2 : Int) * 322574535952805667000646114282512200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85446564155722378535349937931525003030316 rfl
  have hBridge46 : (q11EdgeS002G002082P00LogArgument / pow2z (3 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 134 = 3 := rfl
  have he : (Nat.log2 q11EdgeS002G002082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G002082P00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 186567502583296318488647430211166465656561 : Int) - (Nat.log2 40321816994100708375080764285314025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS002G002082P00LogArgument 3 he hBridge42 hBridge46
theorem q11EdgeS002G002082P00LogDown_exact : rdn (q11EdgeS002G002082P00LogArgument / pow2z q11EdgeS002G002082P00LogK) = q11EdgeS002G002082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G002082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G002082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G002082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P00LogArgument = N3.frac (186567502583296318488647430211166465656561) (40321816994100708375080764285314025000000) := rfl
  have hInt10 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (161287267976402833500323057141256100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (186567502583296318488647430211166465656561 : Int) * 1 * (161287267976402833500323057141256100000000 : Int) = (186567502583296318488647430211166465656561 : Int) * 40321816994100708375080764285314025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082P00LogArgument / pow2z q11EdgeS002G002082P00LogK) = N3.frac (186567502583296318488647430211166465656561) (161287267976402833500323057141256100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (161287267976402833500323057141256100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1271849545405 : Int) * 161287267976402833500323057141256100000000 ≤ (186567502583296318488647430211166465656561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60862114661075022292590410066965184238336 rfl
  have hInt18 : (186567502583296318488647430211166465656561 : Int) * 1099511627776 < ((1271849545405 : Int)+1) * 161287267976402833500323057141256100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100425153315327811207732647074290915761663 rfl
  have hBridge19 : (rdn (q11EdgeS002G002082P00LogArgument / pow2z q11EdgeS002G002082P00LogK)) = N3.frac (1271849545405) 1099511627776 := root129_rdn_cert (1271849545405 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G002082P00LogDown = N3.frac (1271849545405) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1271849545405 : Int) * 1099511627776 = (1271849545405 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G002082P00LogArgument / pow2z q11EdgeS002G002082P00LogK)) = q11EdgeS002G002082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G002082P00LogUp_exact : rup (q11EdgeS002G002082P00LogArgument / pow2z q11EdgeS002G002082P00LogK) = q11EdgeS002G002082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G002082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G002082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G002082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P00LogArgument = N3.frac (186567502583296318488647430211166465656561) (40321816994100708375080764285314025000000) := rfl
  have hInt10 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (161287267976402833500323057141256100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (186567502583296318488647430211166465656561 : Int) * 1 * (161287267976402833500323057141256100000000 : Int) = (186567502583296318488647430211166465656561 : Int) * 40321816994100708375080764285314025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082P00LogArgument / pow2z q11EdgeS002G002082P00LogK) = N3.frac (186567502583296318488647430211166465656561) (161287267976402833500323057141256100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (161287267976402833500323057141256100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1271849545406 : Int)-1) * 161287267976402833500323057141256100000000 < (186567502583296318488647430211166465656561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60862114661075022292590410066965184238335 rfl
  have hInt18 : (186567502583296318488647430211166465656561 : Int) * 1099511627776 ≤ (1271849545406 : Int) * 161287267976402833500323057141256100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 100425153315327811207732647074290915761664 rfl
  have hBridge19 : (rup (q11EdgeS002G002082P00LogArgument / pow2z q11EdgeS002G002082P00LogK)) = N3.frac (1271849545406) 1099511627776 := root129_rup_cert (1271849545406 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G002082P00LogUp = N3.frac (635924772703) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1271849545406 : Int) * 549755813888 = (635924772703 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G002082P00LogArgument / pow2z q11EdgeS002G002082P00LogK)) = q11EdgeS002G002082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G002082P00LogY_exact : logCoordinate q11EdgeS002G002082P00LogDown = q11EdgeS002G002082P00LogY := by
  have hBridge1 : q11EdgeS002G002082P00LogDown = N3.frac (1271849545405) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1271849545405 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (172337917629 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G002082P00LogDown - (1 : Rat)) = N3.frac (172337917629) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1271849545405 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2371361173181 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G002082P00LogDown + (1 : Rat)) = N3.frac (2371361173181) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2371361173181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2371361173181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (172337917629 : Int) * 1099511627776 * (2371361173181 : Int) = (172337917629 : Int) * 1099511627776 * (2371361173181 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G002082P00LogDown - (1 : Rat)) / (q11EdgeS002G002082P00LogDown + (1 : Rat))) = N3.frac (172337917629) (2371361173181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G002082P00LogDown = ((q11EdgeS002G002082P00LogDown - (1 : Rat)) / (q11EdgeS002G002082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G002082P00LogDown = N3.frac (172337917629) (2371361173181) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G002082P00LogY = N3.frac (172337917629) (2371361173181) := rfl
  have hInt23 : (2371361173181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2371361173181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (172337917629 : Int) * 2371361173181 = (172337917629 : Int) * 2371361173181 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G002082P00LogDown = q11EdgeS002G002082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G002082P00LogH0 : Rat := ((309817599211707670666271859844807105195916650822938212990802407724739299659197758734624315920713055286401334423351286652996276 : Rat) / 309271383686116687045128398214528198806917521728230205504101588759371816813403327299868725961413259823415087476879807970639055)
def q11EdgeS002G002082P00LogH1 : Rat := ((55172620643154486288642781283674198099779928788224023127968083278302788556709557538233132482742817143 : Rat) / 164993024056717646628993170132685753526118846919796873642631460178588555401385640264262192622283565765)
def q11EdgeS002G002082P00LogH2 : Rat := ((1963455103241385029054220388016183013751587209600096784437414002018670999456 : Rat) / 9780226624167457721054091617671690152396718888082393555858402368215511079455)
def q11EdgeS002G002082P00LogH3 : Rat := ((49896896492914677050985828883075327433724828300193 : Rat) / 347843189250931873880907755009378316446444992606331)
def q11EdgeS002G002082P00LogH4 : Rat := ((62124195171048355311081140 : Rat) / 556712027553366498692217339)
def q11EdgeS002G002082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G002082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G002082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G002082P00LogP1 : Rat := ((29700357852699988981641 : Rat) / 5623353813670368673658761)
def q11EdgeS002G002082P00LogP2 : Rat := ((882111256578437900398879500964682804235052881 : Rat) / 31622108113721079443718886819034392404222272055121)
def q11EdgeS002G002082P00LogP3 : Rat := ((26199019986274462909192658326417028349029670281086650440166973157721 : Rat) / 177822302257590140382801665775848911861758525237861701015607315785736565081)
def q11EdgeS002G002082P00LogP4 : Rat := ((778120268982390702012307399795083162111992279356161651903544264080484360717966504866400161 : Rat) / 999957721555864525024201031107186385006780890423011355409887637445991244856882668268255712862324641)
def q11EdgeS002G002082P00LogP5 : Rat := ((23110450441216175350922230949004783531057107712264832813114895612166913521385321863202780510084193691455988444201 : Rat) / 5623116067020303400820516331173239978307591304149640100074574341079487578425515041815795017480241087698456135943269235829801)
def q11EdgeS002G002082P00LogP6 : Rat := ((686388648241208758682783647125060572384373926328716896868187346039531353788170251202470596717499974325057208974399308129879321941913841 : Rat) / 31620771180189747537098587257823608528311388423244144889071079987688799674259788689856665619748680103438236669460621172163427335856284735288548536561)
theorem q11EdgeS002G002082P00LogH6_exact : hsum (q11EdgeS002G002082P00LogY ^ 2) 6 0 = q11EdgeS002G002082P00LogH6 := by
  have hBridge1 : q11EdgeS002G002082P00LogY = N3.frac (172337917629) (2371361173181) := rfl
  have hInt2 : (2371361173181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2371361173181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5623353813670368673658761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (172337917629 : Int) * (172337917629 : Int) * (5623353813670368673658761 : Int) = (29700357852699988981641 : Int) * 2371361173181 * 2371361173181 := rfl
  have hBridge6 : (q11EdgeS002G002082P00LogY * q11EdgeS002G002082P00LogY) = N3.frac (29700357852699988981641) (5623353813670368673658761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P00LogY ^ 2) = (q11EdgeS002G002082P00LogY * q11EdgeS002G002082P00LogY) := pow_two q11EdgeS002G002082P00LogY
  have hBridge8 : (q11EdgeS002G002082P00LogY ^ 2) = N3.frac (29700357852699988981641) (5623353813670368673658761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G002082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G002082P00LogH5_exact : hsum (q11EdgeS002G002082P00LogY ^ 2) 5 1 = q11EdgeS002G002082P00LogH5 := by
  have hBridge1 : q11EdgeS002G002082P00LogY = N3.frac (172337917629) (2371361173181) := rfl
  have hInt2 : (2371361173181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2371361173181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5623353813670368673658761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (172337917629 : Int) * (172337917629 : Int) * (5623353813670368673658761 : Int) = (29700357852699988981641 : Int) * 2371361173181 * 2371361173181 := rfl
  have hBridge6 : (q11EdgeS002G002082P00LogY * q11EdgeS002G002082P00LogY) = N3.frac (29700357852699988981641) (5623353813670368673658761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P00LogY ^ 2) = (q11EdgeS002G002082P00LogY * q11EdgeS002G002082P00LogY) := pow_two q11EdgeS002G002082P00LogY
  have hBridge8 : (q11EdgeS002G002082P00LogY ^ 2) = N3.frac (29700357852699988981641) (5623353813670368673658761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5623353813670368673658761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29700357852699988981641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5623353813670368673658761 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G002082P00LogY ^ 2) * q11EdgeS002G002082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G002082P00LogY ^ 2) * q11EdgeS002G002082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G002082P00LogY ^ 2) * q11EdgeS002G002082P00LogH6)) = q11EdgeS002G002082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082P00LogY ^ 2) 5 0 q11EdgeS002G002082P00LogH6 q11EdgeS002G002082P00LogH5 q11EdgeS002G002082P00LogH6_exact hBridge32
theorem q11EdgeS002G002082P00LogH4_exact : hsum (q11EdgeS002G002082P00LogY ^ 2) 4 2 = q11EdgeS002G002082P00LogH4 := by
  have hBridge1 : q11EdgeS002G002082P00LogY = N3.frac (172337917629) (2371361173181) := rfl
  have hInt2 : (2371361173181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2371361173181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5623353813670368673658761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (172337917629 : Int) * (172337917629 : Int) * (5623353813670368673658761 : Int) = (29700357852699988981641 : Int) * 2371361173181 * 2371361173181 := rfl
  have hBridge6 : (q11EdgeS002G002082P00LogY * q11EdgeS002G002082P00LogY) = N3.frac (29700357852699988981641) (5623353813670368673658761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P00LogY ^ 2) = (q11EdgeS002G002082P00LogY * q11EdgeS002G002082P00LogY) := pow_two q11EdgeS002G002082P00LogY
  have hBridge8 : (q11EdgeS002G002082P00LogY ^ 2) = N3.frac (29700357852699988981641) (5623353813670368673658761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P00LogH4 = N3.frac (62124195171048355311081140) (556712027553366498692217339) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5623353813670368673658761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61856891950374055410246371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29700357852699988981641 : Int) * (1 : Int) * (61856891950374055410246371 : Int) = (29700357852699988981641 : Int) * 5623353813670368673658761 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G002082P00LogY ^ 2) * q11EdgeS002G002082P00LogH5) = N3.frac (29700357852699988981641) (61856891950374055410246371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61856891950374055410246371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (556712027553366498692217339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61856891950374055410246371 + (29700357852699988981641 : Int) * 9) * (556712027553366498692217339 : Int) = (62124195171048355311081140 : Int) * 9 * 61856891950374055410246371 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G002082P00LogY ^ 2) * q11EdgeS002G002082P00LogH5)) = N3.frac (62124195171048355311081140) (556712027553366498692217339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (556712027553366498692217339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (556712027553366498692217339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62124195171048355311081140 : Int) * 556712027553366498692217339 = (62124195171048355311081140 : Int) * 556712027553366498692217339 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G002082P00LogY ^ 2) * q11EdgeS002G002082P00LogH5)) = q11EdgeS002G002082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082P00LogY ^ 2) 4 1 q11EdgeS002G002082P00LogH5 q11EdgeS002G002082P00LogH4 q11EdgeS002G002082P00LogH5_exact hBridge32
theorem q11EdgeS002G002082P00LogH3_exact : hsum (q11EdgeS002G002082P00LogY ^ 2) 3 3 = q11EdgeS002G002082P00LogH3 := by
  have hBridge1 : q11EdgeS002G002082P00LogY = N3.frac (172337917629) (2371361173181) := rfl
  have hInt2 : (2371361173181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2371361173181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5623353813670368673658761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (172337917629 : Int) * (172337917629 : Int) * (5623353813670368673658761 : Int) = (29700357852699988981641 : Int) * 2371361173181 * 2371361173181 := rfl
  have hBridge6 : (q11EdgeS002G002082P00LogY * q11EdgeS002G002082P00LogY) = N3.frac (29700357852699988981641) (5623353813670368673658761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P00LogY ^ 2) = (q11EdgeS002G002082P00LogY * q11EdgeS002G002082P00LogY) := pow_two q11EdgeS002G002082P00LogY
  have hBridge8 : (q11EdgeS002G002082P00LogY ^ 2) = N3.frac (29700357852699988981641) (5623353813670368673658761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P00LogH3 = N3.frac (49896896492914677050985828883075327433724828300193) (347843189250931873880907755009378316446444992606331) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082P00LogH4 = N3.frac (62124195171048355311081140) (556712027553366498692217339) := rfl
  have hInt19 : (5623353813670368673658761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (556712027553366498692217339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (347843189250931873880907755009378316446444992606331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29700357852699988981641 : Int) * (62124195171048355311081140 : Int) * (347843189250931873880907755009378316446444992606331 : Int) = (205012314210123639427578167449853655661257927860 : Int) * 5623353813670368673658761 * 556712027553366498692217339 := rfl
  have hBridge23 : ((q11EdgeS002G002082P00LogY ^ 2) * q11EdgeS002G002082P00LogH4) = N3.frac (205012314210123639427578167449853655661257927860) (347843189250931873880907755009378316446444992606331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (347843189250931873880907755009378316446444992606331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (347843189250931873880907755009378316446444992606331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 347843189250931873880907755009378316446444992606331 + (205012314210123639427578167449853655661257927860 : Int) * 7) * (347843189250931873880907755009378316446444992606331 : Int) = (49896896492914677050985828883075327433724828300193 : Int) * 7 * 347843189250931873880907755009378316446444992606331 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G002082P00LogY ^ 2) * q11EdgeS002G002082P00LogH4)) = N3.frac (49896896492914677050985828883075327433724828300193) (347843189250931873880907755009378316446444992606331) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (347843189250931873880907755009378316446444992606331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (347843189250931873880907755009378316446444992606331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (49896896492914677050985828883075327433724828300193 : Int) * 347843189250931873880907755009378316446444992606331 = (49896896492914677050985828883075327433724828300193 : Int) * 347843189250931873880907755009378316446444992606331 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G002082P00LogY ^ 2) * q11EdgeS002G002082P00LogH4)) = q11EdgeS002G002082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082P00LogY ^ 2) 3 2 q11EdgeS002G002082P00LogH4 q11EdgeS002G002082P00LogH3 q11EdgeS002G002082P00LogH4_exact hBridge32
theorem q11EdgeS002G002082P00LogH2_exact : hsum (q11EdgeS002G002082P00LogY ^ 2) 2 4 = q11EdgeS002G002082P00LogH2 := by
  have hBridge1 : q11EdgeS002G002082P00LogY = N3.frac (172337917629) (2371361173181) := rfl
  have hInt2 : (2371361173181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2371361173181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5623353813670368673658761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (172337917629 : Int) * (172337917629 : Int) * (5623353813670368673658761 : Int) = (29700357852699988981641 : Int) * 2371361173181 * 2371361173181 := rfl
  have hBridge6 : (q11EdgeS002G002082P00LogY * q11EdgeS002G002082P00LogY) = N3.frac (29700357852699988981641) (5623353813670368673658761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P00LogY ^ 2) = (q11EdgeS002G002082P00LogY * q11EdgeS002G002082P00LogY) := pow_two q11EdgeS002G002082P00LogY
  have hBridge8 : (q11EdgeS002G002082P00LogY ^ 2) = N3.frac (29700357852699988981641) (5623353813670368673658761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P00LogH2 = N3.frac (1963455103241385029054220388016183013751587209600096784437414002018670999456) (9780226624167457721054091617671690152396718888082393555858402368215511079455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082P00LogH3 = N3.frac (49896896492914677050985828883075327433724828300193) (347843189250931873880907755009378316446444992606331) := rfl
  have hInt19 : (5623353813670368673658761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (347843189250931873880907755009378316446444992606331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1956045324833491544210818323534338030479343777616478711171680473643102215891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29700357852699988981641 : Int) * (49896896492914677050985828883075327433724828300193 : Int) * (1956045324833491544210818323534338030479343777616478711171680473643102215891 : Int) = (1481955681578696968680412896368996654448686396723614653146705675113756713 : Int) * 5623353813670368673658761 * 347843189250931873880907755009378316446444992606331 := rfl
  have hBridge23 : ((q11EdgeS002G002082P00LogY ^ 2) * q11EdgeS002G002082P00LogH3) = N3.frac (1481955681578696968680412896368996654448686396723614653146705675113756713) (1956045324833491544210818323534338030479343777616478711171680473643102215891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1956045324833491544210818323534338030479343777616478711171680473643102215891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9780226624167457721054091617671690152396718888082393555858402368215511079455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1956045324833491544210818323534338030479343777616478711171680473643102215891 + (1481955681578696968680412896368996654448686396723614653146705675113756713 : Int) * 5) * (9780226624167457721054091617671690152396718888082393555858402368215511079455 : Int) = (1963455103241385029054220388016183013751587209600096784437414002018670999456 : Int) * 5 * 1956045324833491544210818323534338030479343777616478711171680473643102215891 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G002082P00LogY ^ 2) * q11EdgeS002G002082P00LogH3)) = N3.frac (1963455103241385029054220388016183013751587209600096784437414002018670999456) (9780226624167457721054091617671690152396718888082393555858402368215511079455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9780226624167457721054091617671690152396718888082393555858402368215511079455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9780226624167457721054091617671690152396718888082393555858402368215511079455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1963455103241385029054220388016183013751587209600096784437414002018670999456 : Int) * 9780226624167457721054091617671690152396718888082393555858402368215511079455 = (1963455103241385029054220388016183013751587209600096784437414002018670999456 : Int) * 9780226624167457721054091617671690152396718888082393555858402368215511079455 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G002082P00LogY ^ 2) * q11EdgeS002G002082P00LogH3)) = q11EdgeS002G002082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082P00LogY ^ 2) 2 3 q11EdgeS002G002082P00LogH3 q11EdgeS002G002082P00LogH2 q11EdgeS002G002082P00LogH3_exact hBridge32
theorem q11EdgeS002G002082P00LogH1_exact : hsum (q11EdgeS002G002082P00LogY ^ 2) 1 5 = q11EdgeS002G002082P00LogH1 := by
  have hBridge1 : q11EdgeS002G002082P00LogY = N3.frac (172337917629) (2371361173181) := rfl
  have hInt2 : (2371361173181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2371361173181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5623353813670368673658761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (172337917629 : Int) * (172337917629 : Int) * (5623353813670368673658761 : Int) = (29700357852699988981641 : Int) * 2371361173181 * 2371361173181 := rfl
  have hBridge6 : (q11EdgeS002G002082P00LogY * q11EdgeS002G002082P00LogY) = N3.frac (29700357852699988981641) (5623353813670368673658761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P00LogY ^ 2) = (q11EdgeS002G002082P00LogY * q11EdgeS002G002082P00LogY) := pow_two q11EdgeS002G002082P00LogY
  have hBridge8 : (q11EdgeS002G002082P00LogY ^ 2) = N3.frac (29700357852699988981641) (5623353813670368673658761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P00LogH1 = N3.frac (55172620643154486288642781283674198099779928788224023127968083278302788556709557538233132482742817143) (164993024056717646628993170132685753526118846919796873642631460178588555401385640264262192622283565765) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082P00LogH2 = N3.frac (1963455103241385029054220388016183013751587209600096784437414002018670999456) (9780226624167457721054091617671690152396718888082393555858402368215511079455) := rfl
  have hInt19 : (5623353813670368673658761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9780226624167457721054091617671690152396718888082393555858402368215511079455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54997674685572548876331056710895251175372948973265624547543820059529518467128546754754064207427855255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29700357852699988981641 : Int) * (1963455103241385029054220388016183013751587209600096784437414002018670999456 : Int) * (54997674685572548876331056710895251175372948973265624547543820059529518467128546754754064207427855255 : Int) = (58315319193979137437241524259648974802326604986132860141421072924423363193670261159689425104987296 : Int) * 5623353813670368673658761 * 9780226624167457721054091617671690152396718888082393555858402368215511079455 := rfl
  have hBridge23 : ((q11EdgeS002G002082P00LogY ^ 2) * q11EdgeS002G002082P00LogH2) = N3.frac (58315319193979137437241524259648974802326604986132860141421072924423363193670261159689425104987296) (54997674685572548876331056710895251175372948973265624547543820059529518467128546754754064207427855255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54997674685572548876331056710895251175372948973265624547543820059529518467128546754754064207427855255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (164993024056717646628993170132685753526118846919796873642631460178588555401385640264262192622283565765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54997674685572548876331056710895251175372948973265624547543820059529518467128546754754064207427855255 + (58315319193979137437241524259648974802326604986132860141421072924423363193670261159689425104987296 : Int) * 3) * (164993024056717646628993170132685753526118846919796873642631460178588555401385640264262192622283565765 : Int) = (55172620643154486288642781283674198099779928788224023127968083278302788556709557538233132482742817143 : Int) * 3 * 54997674685572548876331056710895251175372948973265624547543820059529518467128546754754064207427855255 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G002082P00LogY ^ 2) * q11EdgeS002G002082P00LogH2)) = N3.frac (55172620643154486288642781283674198099779928788224023127968083278302788556709557538233132482742817143) (164993024056717646628993170132685753526118846919796873642631460178588555401385640264262192622283565765) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (164993024056717646628993170132685753526118846919796873642631460178588555401385640264262192622283565765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (164993024056717646628993170132685753526118846919796873642631460178588555401385640264262192622283565765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55172620643154486288642781283674198099779928788224023127968083278302788556709557538233132482742817143 : Int) * 164993024056717646628993170132685753526118846919796873642631460178588555401385640264262192622283565765 = (55172620643154486288642781283674198099779928788224023127968083278302788556709557538233132482742817143 : Int) * 164993024056717646628993170132685753526118846919796873642631460178588555401385640264262192622283565765 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G002082P00LogY ^ 2) * q11EdgeS002G002082P00LogH2)) = q11EdgeS002G002082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082P00LogY ^ 2) 1 4 q11EdgeS002G002082P00LogH2 q11EdgeS002G002082P00LogH1 q11EdgeS002G002082P00LogH2_exact hBridge32
theorem q11EdgeS002G002082P00LogH0_exact : hsum (q11EdgeS002G002082P00LogY ^ 2) 0 6 = q11EdgeS002G002082P00LogH0 := by
  have hBridge1 : q11EdgeS002G002082P00LogY = N3.frac (172337917629) (2371361173181) := rfl
  have hInt2 : (2371361173181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2371361173181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5623353813670368673658761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (172337917629 : Int) * (172337917629 : Int) * (5623353813670368673658761 : Int) = (29700357852699988981641 : Int) * 2371361173181 * 2371361173181 := rfl
  have hBridge6 : (q11EdgeS002G002082P00LogY * q11EdgeS002G002082P00LogY) = N3.frac (29700357852699988981641) (5623353813670368673658761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P00LogY ^ 2) = (q11EdgeS002G002082P00LogY * q11EdgeS002G002082P00LogY) := pow_two q11EdgeS002G002082P00LogY
  have hBridge8 : (q11EdgeS002G002082P00LogY ^ 2) = N3.frac (29700357852699988981641) (5623353813670368673658761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P00LogH0 = N3.frac (309817599211707670666271859844807105195916650822938212990802407724739299659197758734624315920713055286401334423351286652996276) (309271383686116687045128398214528198806917521728230205504101588759371816813403327299868725961413259823415087476879807970639055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082P00LogH1 = N3.frac (55172620643154486288642781283674198099779928788224023127968083278302788556709557538233132482742817143) (164993024056717646628993170132685753526118846919796873642631460178588555401385640264262192622283565765) := rfl
  have hInt19 : (5623353813670368673658761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (164993024056717646628993170132685753526118846919796873642631460178588555401385640264262192622283565765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (309271383686116687045128398214528198806917521728230205504101588759371816813403327299868725961413259823415087476879807970639055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29700357852699988981641 : Int) * (55172620643154486288642781283674198099779928788224023127968083278302788556709557538233132482742817143 : Int) * (309271383686116687045128398214528198806917521728230205504101588759371816813403327299868725961413259823415087476879807970639055 : Int) = (546215525590983621143461630278906388999129094708007486700818965367482845794431434755589959299795462986246946471478682357221 : Int) * 5623353813670368673658761 * 164993024056717646628993170132685753526118846919796873642631460178588555401385640264262192622283565765 := rfl
  have hBridge23 : ((q11EdgeS002G002082P00LogY ^ 2) * q11EdgeS002G002082P00LogH1) = N3.frac (546215525590983621143461630278906388999129094708007486700818965367482845794431434755589959299795462986246946471478682357221) (309271383686116687045128398214528198806917521728230205504101588759371816813403327299868725961413259823415087476879807970639055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (309271383686116687045128398214528198806917521728230205504101588759371816813403327299868725961413259823415087476879807970639055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (309271383686116687045128398214528198806917521728230205504101588759371816813403327299868725961413259823415087476879807970639055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 309271383686116687045128398214528198806917521728230205504101588759371816813403327299868725961413259823415087476879807970639055 + (546215525590983621143461630278906388999129094708007486700818965367482845794431434755589959299795462986246946471478682357221 : Int) * 1) * (309271383686116687045128398214528198806917521728230205504101588759371816813403327299868725961413259823415087476879807970639055 : Int) = (309817599211707670666271859844807105195916650822938212990802407724739299659197758734624315920713055286401334423351286652996276 : Int) * 1 * 309271383686116687045128398214528198806917521728230205504101588759371816813403327299868725961413259823415087476879807970639055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G002082P00LogY ^ 2) * q11EdgeS002G002082P00LogH1)) = N3.frac (309817599211707670666271859844807105195916650822938212990802407724739299659197758734624315920713055286401334423351286652996276) (309271383686116687045128398214528198806917521728230205504101588759371816813403327299868725961413259823415087476879807970639055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (309271383686116687045128398214528198806917521728230205504101588759371816813403327299868725961413259823415087476879807970639055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (309271383686116687045128398214528198806917521728230205504101588759371816813403327299868725961413259823415087476879807970639055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (309817599211707670666271859844807105195916650822938212990802407724739299659197758734624315920713055286401334423351286652996276 : Int) * 309271383686116687045128398214528198806917521728230205504101588759371816813403327299868725961413259823415087476879807970639055 = (309817599211707670666271859844807105195916650822938212990802407724739299659197758734624315920713055286401334423351286652996276 : Int) * 309271383686116687045128398214528198806917521728230205504101588759371816813403327299868725961413259823415087476879807970639055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G002082P00LogY ^ 2) * q11EdgeS002G002082P00LogH1)) = q11EdgeS002G002082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082P00LogY ^ 2) 0 5 q11EdgeS002G002082P00LogH1 q11EdgeS002G002082P00LogH0 q11EdgeS002G002082P00LogH1_exact hBridge32
theorem q11EdgeS002G002082P00LogP0_exact : (q11EdgeS002G002082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G002082P00LogP0 := by
  have hBridge1 : q11EdgeS002G002082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G002082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G002082P00LogP1_exact : (q11EdgeS002G002082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G002082P00LogP1 := by
  have hBridge1 : q11EdgeS002G002082P00LogP1 = N3.frac (29700357852699988981641) (5623353813670368673658761) := rfl
  have hBridge2 : q11EdgeS002G002082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G002082P00LogY = N3.frac (172337917629) (2371361173181) := rfl
  have hInt4 : (2371361173181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2371361173181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5623353813670368673658761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (172337917629 : Int) * (172337917629 : Int) * (5623353813670368673658761 : Int) = (29700357852699988981641 : Int) * 2371361173181 * 2371361173181 := rfl
  have hBridge8 : (q11EdgeS002G002082P00LogY * q11EdgeS002G002082P00LogY) = N3.frac (29700357852699988981641) (5623353813670368673658761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P00LogY ^ 2) = (q11EdgeS002G002082P00LogY * q11EdgeS002G002082P00LogY) := pow_two q11EdgeS002G002082P00LogY
  have hBridge10 : (q11EdgeS002G002082P00LogY ^ 2) = N3.frac (29700357852699988981641) (5623353813670368673658761) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5623353813670368673658761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5623353813670368673658761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (29700357852699988981641 : Int) * (5623353813670368673658761 : Int) = (29700357852699988981641 : Int) * 1 * 5623353813670368673658761 := rfl
  have hBridge15 : (q11EdgeS002G002082P00LogP0 * (q11EdgeS002G002082P00LogY ^ 2)) = N3.frac (29700357852699988981641) (5623353813670368673658761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5623353813670368673658761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5623353813670368673658761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29700357852699988981641 : Int) * 5623353813670368673658761 = (29700357852699988981641 : Int) * 5623353813670368673658761 := rfl
  have hBridge19 : (q11EdgeS002G002082P00LogP0 * (q11EdgeS002G002082P00LogY ^ 2)) = q11EdgeS002G002082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P00LogY ^ 2) 0 q11EdgeS002G002082P00LogP0 q11EdgeS002G002082P00LogP1 q11EdgeS002G002082P00LogP0_exact hBridge19
theorem q11EdgeS002G002082P00LogP2_exact : (q11EdgeS002G002082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G002082P00LogP2 := by
  have hBridge1 : q11EdgeS002G002082P00LogP2 = N3.frac (882111256578437900398879500964682804235052881) (31622108113721079443718886819034392404222272055121) := rfl
  have hBridge2 : q11EdgeS002G002082P00LogP1 = N3.frac (29700357852699988981641) (5623353813670368673658761) := rfl
  have hBridge3 : q11EdgeS002G002082P00LogY = N3.frac (172337917629) (2371361173181) := rfl
  have hInt4 : (2371361173181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2371361173181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5623353813670368673658761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (172337917629 : Int) * (172337917629 : Int) * (5623353813670368673658761 : Int) = (29700357852699988981641 : Int) * 2371361173181 * 2371361173181 := rfl
  have hBridge8 : (q11EdgeS002G002082P00LogY * q11EdgeS002G002082P00LogY) = N3.frac (29700357852699988981641) (5623353813670368673658761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P00LogY ^ 2) = (q11EdgeS002G002082P00LogY * q11EdgeS002G002082P00LogY) := pow_two q11EdgeS002G002082P00LogY
  have hBridge10 : (q11EdgeS002G002082P00LogY ^ 2) = N3.frac (29700357852699988981641) (5623353813670368673658761) := hBridge9.trans hBridge8
  have hInt11 : (5623353813670368673658761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5623353813670368673658761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31622108113721079443718886819034392404222272055121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29700357852699988981641 : Int) * (29700357852699988981641 : Int) * (31622108113721079443718886819034392404222272055121 : Int) = (882111256578437900398879500964682804235052881 : Int) * 5623353813670368673658761 * 5623353813670368673658761 := rfl
  have hBridge15 : (q11EdgeS002G002082P00LogP1 * (q11EdgeS002G002082P00LogY ^ 2)) = N3.frac (882111256578437900398879500964682804235052881) (31622108113721079443718886819034392404222272055121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31622108113721079443718886819034392404222272055121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31622108113721079443718886819034392404222272055121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (882111256578437900398879500964682804235052881 : Int) * 31622108113721079443718886819034392404222272055121 = (882111256578437900398879500964682804235052881 : Int) * 31622108113721079443718886819034392404222272055121 := rfl
  have hBridge19 : (q11EdgeS002G002082P00LogP1 * (q11EdgeS002G002082P00LogY ^ 2)) = q11EdgeS002G002082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P00LogY ^ 2) 1 q11EdgeS002G002082P00LogP1 q11EdgeS002G002082P00LogP2 q11EdgeS002G002082P00LogP1_exact hBridge19
theorem q11EdgeS002G002082P00LogP3_exact : (q11EdgeS002G002082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G002082P00LogP3 := by
  have hBridge1 : q11EdgeS002G002082P00LogP3 = N3.frac (26199019986274462909192658326417028349029670281086650440166973157721) (177822302257590140382801665775848911861758525237861701015607315785736565081) := rfl
  have hBridge2 : q11EdgeS002G002082P00LogP2 = N3.frac (882111256578437900398879500964682804235052881) (31622108113721079443718886819034392404222272055121) := rfl
  have hBridge3 : q11EdgeS002G002082P00LogY = N3.frac (172337917629) (2371361173181) := rfl
  have hInt4 : (2371361173181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2371361173181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5623353813670368673658761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (172337917629 : Int) * (172337917629 : Int) * (5623353813670368673658761 : Int) = (29700357852699988981641 : Int) * 2371361173181 * 2371361173181 := rfl
  have hBridge8 : (q11EdgeS002G002082P00LogY * q11EdgeS002G002082P00LogY) = N3.frac (29700357852699988981641) (5623353813670368673658761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P00LogY ^ 2) = (q11EdgeS002G002082P00LogY * q11EdgeS002G002082P00LogY) := pow_two q11EdgeS002G002082P00LogY
  have hBridge10 : (q11EdgeS002G002082P00LogY ^ 2) = N3.frac (29700357852699988981641) (5623353813670368673658761) := hBridge9.trans hBridge8
  have hInt11 : (31622108113721079443718886819034392404222272055121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5623353813670368673658761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (177822302257590140382801665775848911861758525237861701015607315785736565081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (882111256578437900398879500964682804235052881 : Int) * (29700357852699988981641 : Int) * (177822302257590140382801665775848911861758525237861701015607315785736565081 : Int) = (26199019986274462909192658326417028349029670281086650440166973157721 : Int) * 31622108113721079443718886819034392404222272055121 * 5623353813670368673658761 := rfl
  have hBridge15 : (q11EdgeS002G002082P00LogP2 * (q11EdgeS002G002082P00LogY ^ 2)) = N3.frac (26199019986274462909192658326417028349029670281086650440166973157721) (177822302257590140382801665775848911861758525237861701015607315785736565081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (177822302257590140382801665775848911861758525237861701015607315785736565081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (177822302257590140382801665775848911861758525237861701015607315785736565081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26199019986274462909192658326417028349029670281086650440166973157721 : Int) * 177822302257590140382801665775848911861758525237861701015607315785736565081 = (26199019986274462909192658326417028349029670281086650440166973157721 : Int) * 177822302257590140382801665775848911861758525237861701015607315785736565081 := rfl
  have hBridge19 : (q11EdgeS002G002082P00LogP2 * (q11EdgeS002G002082P00LogY ^ 2)) = q11EdgeS002G002082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P00LogY ^ 2) 2 q11EdgeS002G002082P00LogP2 q11EdgeS002G002082P00LogP3 q11EdgeS002G002082P00LogP2_exact hBridge19
theorem q11EdgeS002G002082P00LogP4_exact : (q11EdgeS002G002082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G002082P00LogP4 := by
  have hBridge1 : q11EdgeS002G002082P00LogP4 = N3.frac (778120268982390702012307399795083162111992279356161651903544264080484360717966504866400161) (999957721555864525024201031107186385006780890423011355409887637445991244856882668268255712862324641) := rfl
  have hBridge2 : q11EdgeS002G002082P00LogP3 = N3.frac (26199019986274462909192658326417028349029670281086650440166973157721) (177822302257590140382801665775848911861758525237861701015607315785736565081) := rfl
  have hBridge3 : q11EdgeS002G002082P00LogY = N3.frac (172337917629) (2371361173181) := rfl
  have hInt4 : (2371361173181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2371361173181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5623353813670368673658761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (172337917629 : Int) * (172337917629 : Int) * (5623353813670368673658761 : Int) = (29700357852699988981641 : Int) * 2371361173181 * 2371361173181 := rfl
  have hBridge8 : (q11EdgeS002G002082P00LogY * q11EdgeS002G002082P00LogY) = N3.frac (29700357852699988981641) (5623353813670368673658761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P00LogY ^ 2) = (q11EdgeS002G002082P00LogY * q11EdgeS002G002082P00LogY) := pow_two q11EdgeS002G002082P00LogY
  have hBridge10 : (q11EdgeS002G002082P00LogY ^ 2) = N3.frac (29700357852699988981641) (5623353813670368673658761) := hBridge9.trans hBridge8
  have hInt11 : (177822302257590140382801665775848911861758525237861701015607315785736565081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5623353813670368673658761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (999957721555864525024201031107186385006780890423011355409887637445991244856882668268255712862324641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26199019986274462909192658326417028349029670281086650440166973157721 : Int) * (29700357852699988981641 : Int) * (999957721555864525024201031107186385006780890423011355409887637445991244856882668268255712862324641 : Int) = (778120268982390702012307399795083162111992279356161651903544264080484360717966504866400161 : Int) * 177822302257590140382801665775848911861758525237861701015607315785736565081 * 5623353813670368673658761 := rfl
  have hBridge15 : (q11EdgeS002G002082P00LogP3 * (q11EdgeS002G002082P00LogY ^ 2)) = N3.frac (778120268982390702012307399795083162111992279356161651903544264080484360717966504866400161) (999957721555864525024201031107186385006780890423011355409887637445991244856882668268255712862324641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (999957721555864525024201031107186385006780890423011355409887637445991244856882668268255712862324641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (999957721555864525024201031107186385006780890423011355409887637445991244856882668268255712862324641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (778120268982390702012307399795083162111992279356161651903544264080484360717966504866400161 : Int) * 999957721555864525024201031107186385006780890423011355409887637445991244856882668268255712862324641 = (778120268982390702012307399795083162111992279356161651903544264080484360717966504866400161 : Int) * 999957721555864525024201031107186385006780890423011355409887637445991244856882668268255712862324641 := rfl
  have hBridge19 : (q11EdgeS002G002082P00LogP3 * (q11EdgeS002G002082P00LogY ^ 2)) = q11EdgeS002G002082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P00LogY ^ 2) 3 q11EdgeS002G002082P00LogP3 q11EdgeS002G002082P00LogP4 q11EdgeS002G002082P00LogP3_exact hBridge19
theorem q11EdgeS002G002082P00LogP5_exact : (q11EdgeS002G002082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G002082P00LogP5 := by
  have hBridge1 : q11EdgeS002G002082P00LogP5 = N3.frac (23110450441216175350922230949004783531057107712264832813114895612166913521385321863202780510084193691455988444201) (5623116067020303400820516331173239978307591304149640100074574341079487578425515041815795017480241087698456135943269235829801) := rfl
  have hBridge2 : q11EdgeS002G002082P00LogP4 = N3.frac (778120268982390702012307399795083162111992279356161651903544264080484360717966504866400161) (999957721555864525024201031107186385006780890423011355409887637445991244856882668268255712862324641) := rfl
  have hBridge3 : q11EdgeS002G002082P00LogY = N3.frac (172337917629) (2371361173181) := rfl
  have hInt4 : (2371361173181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2371361173181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5623353813670368673658761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (172337917629 : Int) * (172337917629 : Int) * (5623353813670368673658761 : Int) = (29700357852699988981641 : Int) * 2371361173181 * 2371361173181 := rfl
  have hBridge8 : (q11EdgeS002G002082P00LogY * q11EdgeS002G002082P00LogY) = N3.frac (29700357852699988981641) (5623353813670368673658761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P00LogY ^ 2) = (q11EdgeS002G002082P00LogY * q11EdgeS002G002082P00LogY) := pow_two q11EdgeS002G002082P00LogY
  have hBridge10 : (q11EdgeS002G002082P00LogY ^ 2) = N3.frac (29700357852699988981641) (5623353813670368673658761) := hBridge9.trans hBridge8
  have hInt11 : (999957721555864525024201031107186385006780890423011355409887637445991244856882668268255712862324641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5623353813670368673658761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5623116067020303400820516331173239978307591304149640100074574341079487578425515041815795017480241087698456135943269235829801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (778120268982390702012307399795083162111992279356161651903544264080484360717966504866400161 : Int) * (29700357852699988981641 : Int) * (5623116067020303400820516331173239978307591304149640100074574341079487578425515041815795017480241087698456135943269235829801 : Int) = (23110450441216175350922230949004783531057107712264832813114895612166913521385321863202780510084193691455988444201 : Int) * 999957721555864525024201031107186385006780890423011355409887637445991244856882668268255712862324641 * 5623353813670368673658761 := rfl
  have hBridge15 : (q11EdgeS002G002082P00LogP4 * (q11EdgeS002G002082P00LogY ^ 2)) = N3.frac (23110450441216175350922230949004783531057107712264832813114895612166913521385321863202780510084193691455988444201) (5623116067020303400820516331173239978307591304149640100074574341079487578425515041815795017480241087698456135943269235829801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5623116067020303400820516331173239978307591304149640100074574341079487578425515041815795017480241087698456135943269235829801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5623116067020303400820516331173239978307591304149640100074574341079487578425515041815795017480241087698456135943269235829801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23110450441216175350922230949004783531057107712264832813114895612166913521385321863202780510084193691455988444201 : Int) * 5623116067020303400820516331173239978307591304149640100074574341079487578425515041815795017480241087698456135943269235829801 = (23110450441216175350922230949004783531057107712264832813114895612166913521385321863202780510084193691455988444201 : Int) * 5623116067020303400820516331173239978307591304149640100074574341079487578425515041815795017480241087698456135943269235829801 := rfl
  have hBridge19 : (q11EdgeS002G002082P00LogP4 * (q11EdgeS002G002082P00LogY ^ 2)) = q11EdgeS002G002082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P00LogY ^ 2) 4 q11EdgeS002G002082P00LogP4 q11EdgeS002G002082P00LogP5 q11EdgeS002G002082P00LogP4_exact hBridge19
theorem q11EdgeS002G002082P00LogP6_exact : (q11EdgeS002G002082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G002082P00LogP6 := by
  have hBridge1 : q11EdgeS002G002082P00LogP6 = N3.frac (686388648241208758682783647125060572384373926328716896868187346039531353788170251202470596717499974325057208974399308129879321941913841) (31620771180189747537098587257823608528311388423244144889071079987688799674259788689856665619748680103438236669460621172163427335856284735288548536561) := rfl
  have hBridge2 : q11EdgeS002G002082P00LogP5 = N3.frac (23110450441216175350922230949004783531057107712264832813114895612166913521385321863202780510084193691455988444201) (5623116067020303400820516331173239978307591304149640100074574341079487578425515041815795017480241087698456135943269235829801) := rfl
  have hBridge3 : q11EdgeS002G002082P00LogY = N3.frac (172337917629) (2371361173181) := rfl
  have hInt4 : (2371361173181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2371361173181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5623353813670368673658761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (172337917629 : Int) * (172337917629 : Int) * (5623353813670368673658761 : Int) = (29700357852699988981641 : Int) * 2371361173181 * 2371361173181 := rfl
  have hBridge8 : (q11EdgeS002G002082P00LogY * q11EdgeS002G002082P00LogY) = N3.frac (29700357852699988981641) (5623353813670368673658761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P00LogY ^ 2) = (q11EdgeS002G002082P00LogY * q11EdgeS002G002082P00LogY) := pow_two q11EdgeS002G002082P00LogY
  have hBridge10 : (q11EdgeS002G002082P00LogY ^ 2) = N3.frac (29700357852699988981641) (5623353813670368673658761) := hBridge9.trans hBridge8
  have hInt11 : (5623116067020303400820516331173239978307591304149640100074574341079487578425515041815795017480241087698456135943269235829801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5623353813670368673658761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31620771180189747537098587257823608528311388423244144889071079987688799674259788689856665619748680103438236669460621172163427335856284735288548536561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23110450441216175350922230949004783531057107712264832813114895612166913521385321863202780510084193691455988444201 : Int) * (29700357852699988981641 : Int) * (31620771180189747537098587257823608528311388423244144889071079987688799674259788689856665619748680103438236669460621172163427335856284735288548536561 : Int) = (686388648241208758682783647125060572384373926328716896868187346039531353788170251202470596717499974325057208974399308129879321941913841 : Int) * 5623116067020303400820516331173239978307591304149640100074574341079487578425515041815795017480241087698456135943269235829801 * 5623353813670368673658761 := rfl
  have hBridge15 : (q11EdgeS002G002082P00LogP5 * (q11EdgeS002G002082P00LogY ^ 2)) = N3.frac (686388648241208758682783647125060572384373926328716896868187346039531353788170251202470596717499974325057208974399308129879321941913841) (31620771180189747537098587257823608528311388423244144889071079987688799674259788689856665619748680103438236669460621172163427335856284735288548536561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31620771180189747537098587257823608528311388423244144889071079987688799674259788689856665619748680103438236669460621172163427335856284735288548536561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31620771180189747537098587257823608528311388423244144889071079987688799674259788689856665619748680103438236669460621172163427335856284735288548536561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (686388648241208758682783647125060572384373926328716896868187346039531353788170251202470596717499974325057208974399308129879321941913841 : Int) * 31620771180189747537098587257823608528311388423244144889071079987688799674259788689856665619748680103438236669460621172163427335856284735288548536561 = (686388648241208758682783647125060572384373926328716896868187346039531353788170251202470596717499974325057208974399308129879321941913841 : Int) * 31620771180189747537098587257823608528311388423244144889071079987688799674259788689856665619748680103438236669460621172163427335856284735288548536561 := rfl
  have hBridge19 : (q11EdgeS002G002082P00LogP5 * (q11EdgeS002G002082P00LogY ^ 2)) = q11EdgeS002G002082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P00LogY ^ 2) 5 q11EdgeS002G002082P00LogP5 q11EdgeS002G002082P00LogP6 q11EdgeS002G002082P00LogP5_exact hBridge19
def q11EdgeS002G002082P00LogPositive : QI := ⟨((1684342336103 : Rat) / 1099511627776), ((1684342336105 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G002082P00LogPositive_exact : logPos q11EdgeS002G002082P00LogArgument q11EdgeS002G002082P00LogK = q11EdgeS002G002082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G002082P00LogArgument q11EdgeS002G002082P00LogK q11EdgeS002G002082P00LogDown q11EdgeS002G002082P00LogUp q11EdgeS002G002082P00LogY q11EdgeS002G002082P00LogH0 q11EdgeS002G002082P00LogP6 q11EdgeS002G002082P00LogPositive
    q11EdgeS002G002082P00LogDown_exact q11EdgeS002G002082P00LogUp_exact q11EdgeS002G002082P00LogY_exact q11EdgeS002G002082P00LogH0_exact q11EdgeS002G002082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082P00LogDown = N3.frac (1271849545405) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G002082P00LogUp = N3.frac (635924772703) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G002082P00LogY = N3.frac (172337917629) (2371361173181) := rfl
  have hBridge7 : q11EdgeS002G002082P00LogH0 = N3.frac (309817599211707670666271859844807105195916650822938212990802407724739299659197758734624315920713055286401334423351286652996276) (309271383686116687045128398214528198806917521728230205504101588759371816813403327299868725961413259823415087476879807970639055) := rfl
  have hBridge8 : q11EdgeS002G002082P00LogP6 = N3.frac (686388648241208758682783647125060572384373926328716896868187346039531353788170251202470596717499974325057208974399308129879321941913841) (31620771180189747537098587257823608528311388423244144889071079987688799674259788689856665619748680103438236669460621172163427335856284735288548536561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1271849545405 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1271849545404 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G002082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2371361173181 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2371361173180 rfl
  have hInt15 : (0 : Int) * 2371361173181 ≤ (172337917629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 172337917629 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G002082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2371361173181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (309271383686116687045128398214528198806917521728230205504101588759371816813403327299868725961413259823415087476879807970639055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (733394151249220851253396702680782935241178738823761038771047067027829953827219535191145626983148739951623174733109442642584624267097183955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (172337917629 : Int) * (309817599211707670666271859844807105195916650822938212990802407724739299659197758734624315920713055286401334423351286652996276 : Int) * (733394151249220851253396702680782935241178738823761038771047067027829953827219535191145626983148739951623174733109442642584624267097183955 : Int) = (53393319892961811879711419330454999618647821676673080814165363077080994730165971117029100627404319816892756175687196253335239319331749604 : Int) * 2371361173181 * 309271383686116687045128398214528198806917521728230205504101588759371816813403327299868725961413259823415087476879807970639055 := rfl
  have hBridge21 : (q11EdgeS002G002082P00LogY * q11EdgeS002G002082P00LogH0) = N3.frac (53393319892961811879711419330454999618647821676673080814165363077080994730165971117029100627404319816892756175687196253335239319331749604) (733394151249220851253396702680782935241178738823761038771047067027829953827219535191145626983148739951623174733109442642584624267097183955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (733394151249220851253396702680782935241178738823761038771047067027829953827219535191145626983148739951623174733109442642584624267097183955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (733394151249220851253396702680782935241178738823761038771047067027829953827219535191145626983148739951623174733109442642584624267097183955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (53393319892961811879711419330454999618647821676673080814165363077080994730165971117029100627404319816892756175687196253335239319331749604 : Int) * (733394151249220851253396702680782935241178738823761038771047067027829953827219535191145626983148739951623174733109442642584624267097183955 : Int) = (106786639785923623759422838660909999237295643353346161628330726154161989460331942234058201254808639633785512351374392506670478638663499208 : Int) * 1 * 733394151249220851253396702680782935241178738823761038771047067027829953827219535191145626983148739951623174733109442642584624267097183955 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G002082P00LogY * q11EdgeS002G002082P00LogH0)) = N3.frac (106786639785923623759422838660909999237295643353346161628330726154161989460331942234058201254808639633785512351374392506670478638663499208) (733394151249220851253396702680782935241178738823761038771047067027829953827219535191145626983148739951623174733109442642584624267097183955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2371361173181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (31620771180189747537098587257823608528311388423244144889071079987688799674259788689856665619748680103438236669460621172163427335856284735288548536561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (74984269042742713665762311200570290040455370904227217194136741344904403032286383155351657538780058492465569340266072737302472427018004677085834488213953631170541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (172337917629 : Int) * (686388648241208758682783647125060572384373926328716896868187346039531353788170251202470596717499974325057208974399308129879321941913841 : Int) * (74984269042742713665762311200570290040455370904227217194136741344904403032286383155351657538780058492465569340266072737302472427018004677085834488213953631170541 : Int) = (118290790322074090777266906718666891585213825842373726949730158912300873826908541866359615898394988358041324150942667534241732618535919852873002989 : Int) * 2371361173181 * 31620771180189747537098587257823608528311388423244144889071079987688799674259788689856665619748680103438236669460621172163427335856284735288548536561 := rfl
  have hBridge31 : (q11EdgeS002G002082P00LogY * q11EdgeS002G002082P00LogP6) = N3.frac (118290790322074090777266906718666891585213825842373726949730158912300873826908541866359615898394988358041324150942667534241732618535919852873002989) (74984269042742713665762311200570290040455370904227217194136741344904403032286383155351657538780058492465569340266072737302472427018004677085834488213953631170541) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2371361173181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2371361173181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5623353813670368673658761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (172337917629 : Int) * (172337917629 : Int) * (5623353813670368673658761 : Int) = (29700357852699988981641 : Int) * 2371361173181 * 2371361173181 := rfl
  have hBridge36 : (q11EdgeS002G002082P00LogY * q11EdgeS002G002082P00LogY) = N3.frac (29700357852699988981641) (5623353813670368673658761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G002082P00LogY ^ 2) = (q11EdgeS002G002082P00LogY * q11EdgeS002G002082P00LogY) := pow_two q11EdgeS002G002082P00LogY
  have hBridge38 : (q11EdgeS002G002082P00LogY ^ 2) = N3.frac (29700357852699988981641) (5623353813670368673658761) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5623353813670368673658761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5623353813670368673658761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5623353813670368673658761 - (29700357852699988981641 : Int) * 1) * (5623353813670368673658761 : Int) = (5593653455817668684677120 : Int) * 1 * 5623353813670368673658761 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G002082P00LogY ^ 2)) = N3.frac (5593653455817668684677120) (5623353813670368673658761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (74984269042742713665762311200570290040455370904227217194136741344904403032286383155351657538780058492465569340266072737302472427018004677085834488213953631170541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5623353813670368673658761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (74588231429303094757699032065446659691427195286574493703806685901501412900899525923872970924304614562647057300350144663177900853278976795198455167515047462174720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5593653455817668684677120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (118290790322074090777266906718666891585213825842373726949730158912300873826908541866359615898394988358041324150942667534241732618535919852873002989 : Int) * 5623353813670368673658761 * (74588231429303094757699032065446659691427195286574493703806685901501412900899525923872970924304614562647057300350144663177900853278976795198455167515047462174720 : Int) = (118290790322074090777266906718666891585213825842373726949730158912300873826908541866359615898394988358041324150942667534241732618535919852873002989 : Int) * 74984269042742713665762311200570290040455370904227217194136741344904403032286383155351657538780058492465569340266072737302472427018004677085834488213953631170541 * (5593653455817668684677120 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G002082P00LogY * q11EdgeS002G002082P00LogP6) / ((1 : Rat) - (q11EdgeS002G002082P00LogY ^ 2))) = N3.frac (118290790322074090777266906718666891585213825842373726949730158912300873826908541866359615898394988358041324150942667534241732618535919852873002989) (74588231429303094757699032065446659691427195286574493703806685901501412900899525923872970924304614562647057300350144663177900853278976795198455167515047462174720) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (74588231429303094757699032065446659691427195286574493703806685901501412900899525923872970924304614562647057300350144663177900853278976795198455167515047462174720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (37294115714651547378849516032723329845713597643287246851903342950750706450449762961936485462152307281323528650175072331588950426639488397599227583757523731087360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (118290790322074090777266906718666891585213825842373726949730158912300873826908541866359615898394988358041324150942667534241732618535919852873002989 : Int) * (37294115714651547378849516032723329845713597643287246851903342950750706450449762961936485462152307281323528650175072331588950426639488397599227583757523731087360 : Int) = (118290790322074090777266906718666891585213825842373726949730158912300873826908541866359615898394988358041324150942667534241732618535919852873002989 : Int) * 1 * 74588231429303094757699032065446659691427195286574493703806685901501412900899525923872970924304614562647057300350144663177900853278976795198455167515047462174720 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G002082P00LogY * q11EdgeS002G002082P00LogP6) / ((1 : Rat) - (q11EdgeS002G002082P00LogY ^ 2)))) = N3.frac (118290790322074090777266906718666891585213825842373726949730158912300873826908541866359615898394988358041324150942667534241732618535919852873002989) (37294115714651547378849516032723329845713597643287246851903342950750706450449762961936485462152307281323528650175072331588950426639488397599227583757523731087360) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G002082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G002082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G002082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G002082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((635924772703 : Int) * 1099511627776 - (1271849545405 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G002082P00LogUp - q11EdgeS002G002082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1271849545405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1271849545405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1271849545405 : Int) = (1 : Int) * 1099511627776 * (1271849545405 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G002082P00LogUp - q11EdgeS002G002082P00LogDown) / q11EdgeS002G002082P00LogDown) = N3.frac (1) (1271849545405) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (733394151249220851253396702680782935241178738823761038771047067027829953827219535191145626983148739951623174733109442642584624267097183955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (37294115714651547378849516032723329845713597643287246851903342950750706450449762961936485462152307281323528650175072331588950426639488397599227583757523731087360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (410235272861167021167344676359956628302849574076159715370936772458257770954947392581301340083675380094558815151925795647478454693034372373591503421332761041960960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((106786639785923623759422838660909999237295643353346161628330726154161989460331942234058201254808639633785512351374392506670478638663499208 : Int) * 37294115714651547378849516032723329845713597643287246851903342950750706450449762961936485462152307281323528650175072331588950426639488397599227583757523731087360 - (118290790322074090777266906718666891585213825842373726949730158912300873826908541866359615898394988358041324150942667534241732618535919852873002989 : Int) * 733394151249220851253396702680782935241178738823761038771047067027829953827219535191145626983148739951623174733109442642584624267097183955) * (410235272861167021167344676359956628302849574076159715370936772458257770954947392581301340083675380094558815151925795647478454693034372373591503421332761041960960 : Int) = (59732745667367521771592580282724430052539808077469408038567946012742883958999231736663677189350673701857746071933482798924972092582635248087373410086841482539217 : Int) * 733394151249220851253396702680782935241178738823761038771047067027829953827219535191145626983148739951623174733109442642584624267097183955 * 37294115714651547378849516032723329845713597643287246851903342950750706450449762961936485462152307281323528650175072331588950426639488397599227583757523731087360 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G002082P00LogY * q11EdgeS002G002082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G002082P00LogY * q11EdgeS002G002082P00LogP6) / ((1 : Rat) - (q11EdgeS002G002082P00LogY ^ 2))))) = N3.frac (59732745667367521771592580282724430052539808077469408038567946012742883958999231736663677189350673701857746071933482798924972092582635248087373410086841482539217) (410235272861167021167344676359956628302849574076159715370936772458257770954947392581301340083675380094558815151925795647478454693034372373591503421332761041960960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G002082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (410235272861167021167344676359956628302849574076159715370936772458257770954947392581301340083675380094558815151925795647478454693034372373591503421332761041960960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (39123084341160490147337405811305678205761868865600558793157269712281968207831134088640340813033617028671151652519778790233464688590466725691938726552272896000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((59732745667367521771592580282724430052539808077469408038567946012742883958999231736663677189350673701857746071933482798924972092582635248087373410086841482539217 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 410235272861167021167344676359956628302849574076159715370936772458257770954947392581301340083675380094558815151925795647478454693034372373591503421332761041960960) * (39123084341160490147337405811305678205761868865600558793157269712281968207831134088640340813033617028671151652519778790233464688590466725691938726552272896000000000000000000000 : Int) = (59932669750908189756957082977207912482712156634819999751497910411949982760103183623986533452947624168504868408260001504920663554149073342666757806176694298160380667543898213889 : Int) * 410235272861167021167344676359956628302849574076159715370936772458257770954947392581301340083675380094558815151925795647478454693034372373591503421332761041960960 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G002082P00LogY * q11EdgeS002G002082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G002082P00LogY * q11EdgeS002G002082P00LogP6) / ((1 : Rat) - (q11EdgeS002G002082P00LogY ^ 2))))) + ((q11EdgeS002G002082P00LogK : Rat) * L2.lo)) = N3.frac (59932669750908189756957082977207912482712156634819999751497910411949982760103183623986533452947624168504868408260001504920663554149073342666757806176694298160380667543898213889) (39123084341160490147337405811305678205761868865600558793157269712281968207831134088640340813033617028671151652519778790233464688590466725691938726552272896000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (733394151249220851253396702680782935241178738823761038771047067027829953827219535191145626983148739951623174733109442642584624267097183955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (37294115714651547378849516032723329845713597643287246851903342950750706450449762961936485462152307281323528650175072331588950426639488397599227583757523731087360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (82047054572233404233468935271991325660569914815231943074187354491651554190989478516260268016735076018911763030385159129495690938606874474718300684266552208392192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((106786639785923623759422838660909999237295643353346161628330726154161989460331942234058201254808639633785512351374392506670478638663499208 : Int) * 37294115714651547378849516032723329845713597643287246851903342950750706450449762961936485462152307281323528650175072331588950426639488397599227583757523731087360 + (118290790322074090777266906718666891585213825842373726949730158912300873826908541866359615898394988358041324150942667534241732618535919852873002989 : Int) * 733394151249220851253396702680782935241178738823761038771047067027829953827219535191145626983148739951623174733109442642584624267097183955) * (82047054572233404233468935271991325660569914815231943074187354491651554190989478516260268016735076018911763030385159129495690938606874474718300684266552208392192 : Int) = (11946549133474024833795933182544305984897523749816856548547295646947155604499060471177573835454346722681502152335471941611258566253677713240996240064720937720995 : Int) * 733394151249220851253396702680782935241178738823761038771047067027829953827219535191145626983148739951623174733109442642584624267097183955 * 37294115714651547378849516032723329845713597643287246851903342950750706450449762961936485462152307281323528650175072331588950426639488397599227583757523731087360 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G002082P00LogY * q11EdgeS002G002082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G002082P00LogY * q11EdgeS002G002082P00LogP6) / ((1 : Rat) - (q11EdgeS002G002082P00LogY ^ 2))))) = N3.frac (11946549133474024833795933182544305984897523749816856548547295646947155604499060471177573835454346722681502152335471941611258566253677713240996240064720937720995) (82047054572233404233468935271991325660569914815231943074187354491651554190989478516260268016735076018911763030385159129495690938606874474718300684266552208392192) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (82047054572233404233468935271991325660569914815231943074187354491651554190989478516260268016735076018911763030385159129495690938606874474718300684266552208392192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1271849545405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (410235272861167021167344676359956628302849574076159715370936772458257770954947392581301340083675380094558815151925795647478454693034372373591503421332761041960960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((11946549133474024833795933182544305984897523749816856548547295646947155604499060471177573835454346722681502152335471941611258566253677713240996240064720937720995 : Int) * 1271849545405 + (1 : Int) * 82047054572233404233468935271991325660569914815231943074187354491651554190989478516260268016735076018911763030385159129495690938606874474718300684266552208392192) * (410235272861167021167344676359956628302849574076159715370936772458257770954947392581301340083675380094558815151925795647478454693034372373591503421332761041960960 : Int) = (59732745667692674327796237417526866955853066248300743394844108741666019065394374312218068006149382670858113153351812716193959246325150297086479350615103792418607 : Int) * 82047054572233404233468935271991325660569914815231943074187354491651554190989478516260268016735076018911763030385159129495690938606874474718300684266552208392192 * 1271849545405 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G002082P00LogY * q11EdgeS002G002082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G002082P00LogY * q11EdgeS002G002082P00LogP6) / ((1 : Rat) - (q11EdgeS002G002082P00LogY ^ 2))))) + ((q11EdgeS002G002082P00LogUp - q11EdgeS002G002082P00LogDown) / q11EdgeS002G002082P00LogDown)) = N3.frac (59732745667692674327796237417526866955853066248300743394844108741666019065394374312218068006149382670858113153351812716193959246325150297086479350615103792418607) (410235272861167021167344676359956628302849574076159715370936772458257770954947392581301340083675380094558815151925795647478454693034372373591503421332761041960960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G002082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (410235272861167021167344676359956628302849574076159715370936772458257770954947392581301340083675380094558815151925795647478454693034372373591503421332761041960960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (39123084341160490147337405811305678205761868865600558793157269712281968207831134088640340813033617028671151652519778790233464688590466725691938726552272896000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((59732745667692674327796237417526866955853066248300743394844108741666019065394374312218068006149382670858113153351812716193959246325150297086479350615103792418607 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 410235272861167021167344676359956628302849574076159715370936772458257770954947392581301340083675380094558815151925795647478454693034372373591503421332761041960960) * (39123084341160490147337405811305678205761868865600558793157269712281968207831134088640340813033617028671151652519778790233464688590466725691938726552272896000000000000000000000 : Int) = (59932669750939198721211855895959130414998223407619610710825785728290949417468698009254831254795902572184045669763762861032009301528983491315407293663946634150005931410576978431 : Int) * 410235272861167021167344676359956628302849574076159715370936772458257770954947392581301340083675380094558815151925795647478454693034372373591503421332761041960960 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G002082P00LogY * q11EdgeS002G002082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G002082P00LogY * q11EdgeS002G002082P00LogP6) / ((1 : Rat) - (q11EdgeS002G002082P00LogY ^ 2))))) + ((q11EdgeS002G002082P00LogUp - q11EdgeS002G002082P00LogDown) / q11EdgeS002G002082P00LogDown)) + ((q11EdgeS002G002082P00LogK : Rat) * L2.hi)) = N3.frac (59932669750939198721211855895959130414998223407619610710825785728290949417468698009254831254795902572184045669763762861032009301528983491315407293663946634150005931410576978431) (39123084341160490147337405811305678205761868865600558793157269712281968207831134088640340813033617028671151652519778790233464688590466725691938726552272896000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (39123084341160490147337405811305678205761868865600558793157269712281968207831134088640340813033617028671151652519778790233464688590466725691938726552272896000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1684342336103 : Int) * 39123084341160490147337405811305678205761868865600558793157269712281968207831134088640340813033617028671151652519778790233464688590466725691938726552272896000000000000000000000 ≤ (59932669750908189756957082977207912482712156634819999751497910411949982760103183623986533452947624168504868408260001504920663554149073342666757806176694298160380667543898213889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37541561190571355272238123732073080809628593800668933043487264635120126332950595162783298440857271578079264552903343812459014550486944397501610252048865794993017089553401380864 rfl
  have hInt114 : (59932669750908189756957082977207912482712156634819999751497910411949982760103183623986533452947624168504868408260001504920663554149073342666757806176694298160380667543898213889 : Int) * 1099511627776 < ((1684342336103 : Int)+1) * 39123084341160490147337405811305678205761868865600558793157269712281968207831134088640340813033617028671151652519778790233464688590466725691938726552272896000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1581523150589134875099282079232597396133275064931625749670005077161841874880538925857042372176345450591887099616434977774450138103522328190328474503407101006982910446598619135 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G002082P00LogY * q11EdgeS002G002082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G002082P00LogY * q11EdgeS002G002082P00LogP6) / ((1 : Rat) - (q11EdgeS002G002082P00LogY ^ 2))))) + ((q11EdgeS002G002082P00LogK : Rat) * L2.lo))) = N3.frac (1684342336103) 1099511627776 := root129_rdn_cert (1684342336103 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (39123084341160490147337405811305678205761868865600558793157269712281968207831134088640340813033617028671151652519778790233464688590466725691938726552272896000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1684342336105 : Int)-1) * 39123084341160490147337405811305678205761868865600558793157269712281968207831134088640340813033617028671151652519778790233464688590466725691938726552272896000000000000000000000 < (59932669750939198721211855895959130414998223407619610710825785728290949417468698009254831254795902572184045669763762861032009301528983491315407293663946634150005931410576978431 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32513193612824035798294939831141624849394131485189494211957176596136539679009571673066246640342672621854783105014533225845844483195202362986631519107934621298501338020452499455 rfl
  have hInt118 : (59932669750939198721211855895959130414998223407619610710825785728290949417468698009254831254795902572184045669763762861032009301528983491315407293663946634150005931410576978431 : Int) * 1099511627776 ≤ (1684342336105 : Int) * 39123084341160490147337405811305678205761868865600558793157269712281968207831134088640340813033617028671151652519778790233464688590466725691938726552272896000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6609890728336454349042465980164053356367737380411064581200093116145428528821562415574094172690944406816368547505245564387620205395264362705307207444338274701498661979547500544 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G002082P00LogY * q11EdgeS002G002082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G002082P00LogY * q11EdgeS002G002082P00LogP6) / ((1 : Rat) - (q11EdgeS002G002082P00LogY ^ 2))))) + ((q11EdgeS002G002082P00LogUp - q11EdgeS002G002082P00LogDown) / q11EdgeS002G002082P00LogDown)) + ((q11EdgeS002G002082P00LogK : Rat) * L2.hi))) = N3.frac (1684342336105) 1099511627776 := root129_rup_cert (1684342336105 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G002082P00LogPositive.lo = N3.frac (1684342336103) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G002082P00LogPositive.hi = N3.frac (1684342336105) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1684342336103 : Int) * 1099511627776 = (1684342336103 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G002082P00LogY * q11EdgeS002G002082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G002082P00LogY * q11EdgeS002G002082P00LogP6) / ((1 : Rat) - (q11EdgeS002G002082P00LogY ^ 2))))) + ((q11EdgeS002G002082P00LogK : Rat) * L2.lo))) = q11EdgeS002G002082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1684342336105 : Int) * 1099511627776 = (1684342336105 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G002082P00LogY * q11EdgeS002G002082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G002082P00LogY * q11EdgeS002G002082P00LogP6) / ((1 : Rat) - (q11EdgeS002G002082P00LogY ^ 2))))) + ((q11EdgeS002G002082P00LogUp - q11EdgeS002G002082P00LogDown) / q11EdgeS002G002082P00LogDown)) + ((q11EdgeS002G002082P00LogK : Rat) * L2.hi))) = q11EdgeS002G002082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G002082P00LogValue : QI := ⟨((1684342336103 : Rat) / 1099511627776), ((1684342336105 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G002082P00LogValue_exact : logI q11EdgeS002G002082P00LogArgument = q11EdgeS002G002082P00LogValue := by
  refine q11LogI082_exact q11EdgeS002G002082P00LogArgument q11EdgeS002G002082P00LogK q11EdgeS002G002082P00LogPositive q11EdgeS002G002082P00LogValue q11EdgeS002G002082P00LogK_exact q11EdgeS002G002082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082P00LogArgument = N3.frac (186567502583296318488647430211166465656561) (40321816994100708375080764285314025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40321816994100708375080764285314025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40321816994100708375080764285314024999999 rfl
  have hInt7 : (0 : Int) * 40321816994100708375080764285314025000000 < (186567502583296318488647430211166465656561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 186567502583296318488647430211166465656560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G002082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G002082P00LogPositive.lo = N3.frac (1684342336103) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G002082P00LogPositive.hi = N3.frac (1684342336105) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G002082P00LogValue.lo = N3.frac (1684342336103) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G002082P00LogValue.hi = N3.frac (1684342336105) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1684342336103 : Int) * 1099511627776 = (1684342336103 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G002082P00LogPositive.lo = q11EdgeS002G002082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1684342336105 : Int) * 1099511627776 = (1684342336105 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G002082P00LogPositive.hi = q11EdgeS002G002082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G002082P00AtanMagnitude : Rat := ((430958667117525674919 : Rat) / 29019473110000000000)
def q11EdgeS002G002082P00AtanReduced : Rat := ((29019473110000000000 : Rat) / 430958667117525674919)
def q11EdgeS002G002082P00AtanRatio : Rat := ((29019473110000000000 : Rat) / 430958667117525674919)
def q11EdgeS002G002082P00AtanDown : Rat := ((37018919157 : Rat) / 549755813888)
def q11EdgeS002G002082P00AtanUp : Rat := ((74037838315 : Rat) / 1099511627776)
def q11EdgeS002G002082P00AtanIndex : Nat := 0
theorem q11EdgeS002G002082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G002082P00AtanArgument = q11EdgeS002G002082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G002082P00AtanArgument = N3.frac (430958667117525674919) (29019473110000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (29019473110000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29019473109999999999 rfl
  have hInt5 : (0 : Int) * 29019473110000000000 ≤ (430958667117525674919 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 430958667117525674919 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G002082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G002082P00AtanMagnitude = N3.frac (430958667117525674919) (29019473110000000000) := rfl
  have hInt8 : (29019473110000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29019473110000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (430958667117525674919 : Int) * 29019473110000000000 = (430958667117525674919 : Int) * 29019473110000000000 := rfl
  have hBridge11 : q11EdgeS002G002082P00AtanArgument = q11EdgeS002G002082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G002082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G002082P00AtanMagnitude = q11EdgeS002G002082P00AtanReduced := by
  have hBridge1 : q11EdgeS002G002082P00AtanMagnitude = N3.frac (430958667117525674919) (29019473110000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (29019473110000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29019473109999999999 rfl
  have hInt5 : (1 : Int) * 29019473110000000000 < (430958667117525674919 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 401939194007525674918 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G002082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (29019473110000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (430958667117525674919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (430958667117525674919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 29019473110000000000 * (430958667117525674919 : Int) = (29019473110000000000 : Int) * 1 * (430958667117525674919 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G002082P00AtanMagnitude) = N3.frac (29019473110000000000) (430958667117525674919) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G002082P00AtanReduced = N3.frac (29019473110000000000) (430958667117525674919) := rfl
  have hInt14 : (430958667117525674919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (430958667117525674919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (29019473110000000000 : Int) * 430958667117525674919 = (29019473110000000000 : Int) * 430958667117525674919 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G002082P00AtanMagnitude) = q11EdgeS002G002082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G002082P00AtanIndex_exact : atIdx q11EdgeS002G002082P00AtanReduced = q11EdgeS002G002082P00AtanIndex := by
  have hBridge1 : q11EdgeS002G002082P00AtanReduced = N3.frac (29019473110000000000) (430958667117525674919) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (430958667117525674919 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 430958667117525674918 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (29019473110000000000 : Int) * 8 < (1 : Int) * 430958667117525674919 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 198802882237525674918 rfl
  have hBridge13 : q11EdgeS002G002082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G002082P00AtanIndex]
theorem q11EdgeS002G002082P00AtanRatio_exact : (q11EdgeS002G002082P00AtanReduced - (q11EdgeS002G002082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G002082P00AtanReduced * ((q11EdgeS002G002082P00AtanIndex : Rat) / 4)) = q11EdgeS002G002082P00AtanRatio := by
  have hBridge1 : q11EdgeS002G002082P00AtanReduced = N3.frac (29019473110000000000) (430958667117525674919) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G002082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G002082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G002082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G002082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (430958667117525674919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (430958667117525674919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((29019473110000000000 : Int) * 1 - (0 : Int) * 430958667117525674919) * (430958667117525674919 : Int) = (29019473110000000000 : Int) * 430958667117525674919 * 1 := rfl
  have hBridge16 : (q11EdgeS002G002082P00AtanReduced - ((q11EdgeS002G002082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (29019473110000000000) (430958667117525674919) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (430958667117525674919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29019473110000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 430958667117525674919 * 1 := rfl
  have hBridge22 : (q11EdgeS002G002082P00AtanReduced * ((q11EdgeS002G002082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G002082P00AtanReduced * ((q11EdgeS002G002082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (430958667117525674919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (430958667117525674919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (29019473110000000000 : Int) * 1 * (430958667117525674919 : Int) = (29019473110000000000 : Int) * 430958667117525674919 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G002082P00AtanReduced - ((q11EdgeS002G002082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G002082P00AtanReduced * ((q11EdgeS002G002082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (29019473110000000000) (430958667117525674919) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G002082P00AtanRatio = N3.frac (29019473110000000000) (430958667117525674919) := rfl
  have hInt35 : (430958667117525674919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (430958667117525674919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (29019473110000000000 : Int) * 430958667117525674919 = (29019473110000000000 : Int) * 430958667117525674919 := rfl
  have hBridge38 : ((q11EdgeS002G002082P00AtanReduced - ((q11EdgeS002G002082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G002082P00AtanReduced * ((q11EdgeS002G002082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G002082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G002082P00AtanDown_exact : rdn q11EdgeS002G002082P00AtanRatio = q11EdgeS002G002082P00AtanDown := by
  have hBridge1 : q11EdgeS002G002082P00AtanRatio = N3.frac (29019473110000000000) (430958667117525674919) := rfl
  have hInt2 : 0 < (430958667117525674919 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (74037838314 : Int) * 430958667117525674919 ≤ (29019473110000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 313646747963352953434 rfl
  have hInt4 : (29019473110000000000 : Int) * 1099511627776 < ((74037838314 : Int)+1) * 430958667117525674919 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117311919154172721484 rfl
  have hBridge5 : (rdn q11EdgeS002G002082P00AtanRatio) = N3.frac (74037838314) 1099511627776 := root129_rdn_cert (74037838314 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G002082P00AtanDown = N3.frac (37018919157) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (74037838314 : Int) * 549755813888 = (37018919157 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G002082P00AtanRatio) = q11EdgeS002G002082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G002082P00AtanUp_exact : rup q11EdgeS002G002082P00AtanRatio = q11EdgeS002G002082P00AtanUp := by
  have hBridge1 : q11EdgeS002G002082P00AtanRatio = N3.frac (29019473110000000000) (430958667117525674919) := rfl
  have hInt2 : 0 < (430958667117525674919 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((74037838315 : Int)-1) * 430958667117525674919 < (29019473110000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 313646747963352953433 rfl
  have hInt4 : (29019473110000000000 : Int) * 1099511627776 ≤ (74037838315 : Int) * 430958667117525674919 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 117311919154172721485 rfl
  have hBridge5 : (rup q11EdgeS002G002082P00AtanRatio) = N3.frac (74037838315) 1099511627776 := root129_rup_cert (74037838315 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G002082P00AtanUp = N3.frac (74037838315) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (74037838315 : Int) * 1099511627776 = (74037838315 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G002082P00AtanRatio) = q11EdgeS002G002082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G002082P00AtanH0 : Rat := ((88127456527613699141367418666095964283893543715585048976014649956821350664403147752796900176823616021750451338783093023 : Rat) / (35 * 2 ^ 390))
def q11EdgeS002G002082P00AtanH1 : Rat := ((291237556592826873050606448128897414224587336114109818774615067236503319390117564491589009819899 : Rat) / (105 * 2 ^ 312))
def q11EdgeS002G002082P00AtanH2 : Rat := ((192625208567429323818383005896703631670673054845366264634538148295536463 : Rat) / (35 * 2 ^ 234))
def q11EdgeS002G002082P00AtanH3 : Rat := ((91022908900621210064204346839817619391719696485 : Rat) / (7 * 2 ^ 156))
def q11EdgeS002G002082P00AtanH4 : Rat := ((301110218232750701466013 : Rat) / (9 * 2 ^ 78))
def q11EdgeS002G002082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G002082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G002082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G002082P00AtanP1 : Rat := ((1370400375552501590649 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G002082P00AtanP2 : Rat := ((1877997189314437399332230194419675164241201 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G002082P00AtanP3 : Rat := ((2573608053523047439289490856970637745283825492555518877602129449 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G002082P00AtanP4 : Rat := ((3526873443072926825223668442540963286991728440189915260794197385526867034522105922401 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G002082P00AtanP5 : Rat := ((4833228690913283260949582113977860471061563951738066397921370736187351879217103029347036418054815861228249 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G002082P00AtanP6 : Rat := ((6623458413158689012986503159286302595405051814579622610427265630440308204510024756773343460960930575592557495996777419353043601 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G002082P00AtanH6_exact : hsum (-q11EdgeS002G002082P00AtanDown ^ 2) 6 0 = q11EdgeS002G002082P00AtanH6 := by
  have hBridge1 : q11EdgeS002G002082P00AtanDown = N3.frac (37018919157) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37018919157 : Int) * (37018919157 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1370400375552501590649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G002082P00AtanDown * q11EdgeS002G002082P00AtanDown) = N3.frac (1370400375552501590649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P00AtanDown ^ 2) = (q11EdgeS002G002082P00AtanDown * q11EdgeS002G002082P00AtanDown) := pow_two q11EdgeS002G002082P00AtanDown
  have hBridge8 : (q11EdgeS002G002082P00AtanDown ^ 2) = N3.frac (1370400375552501590649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082P00AtanDown ^ 2)) = N3.frac (-1370400375552501590649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1370400375552501590649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G002082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G002082P00AtanH5_exact : hsum (-q11EdgeS002G002082P00AtanDown ^ 2) 5 1 = q11EdgeS002G002082P00AtanH5 := by
  have hBridge1 : q11EdgeS002G002082P00AtanDown = N3.frac (37018919157) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37018919157 : Int) * (37018919157 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1370400375552501590649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G002082P00AtanDown * q11EdgeS002G002082P00AtanDown) = N3.frac (1370400375552501590649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P00AtanDown ^ 2) = (q11EdgeS002G002082P00AtanDown * q11EdgeS002G002082P00AtanDown) := pow_two q11EdgeS002G002082P00AtanDown
  have hBridge8 : (q11EdgeS002G002082P00AtanDown ^ 2) = N3.frac (1370400375552501590649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082P00AtanDown ^ 2)) = N3.frac (-1370400375552501590649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1370400375552501590649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1370400375552501590649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G002082P00AtanDown ^ 2)) * q11EdgeS002G002082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G002082P00AtanDown ^ 2)) * q11EdgeS002G002082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G002082P00AtanDown ^ 2)) * q11EdgeS002G002082P00AtanH6)) = q11EdgeS002G002082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082P00AtanDown ^ 2) 5 0 q11EdgeS002G002082P00AtanH6 q11EdgeS002G002082P00AtanH5 q11EdgeS002G002082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f4d25e6f1e9fa753 : q11EdgeS002G002082P00AtanH4 = N3.frac (301110218232750701466013) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G002082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P00AtanH4_exact : hsum (-q11EdgeS002G002082P00AtanDown ^ 2) 4 2 = q11EdgeS002G002082P00AtanH4 := by
  have hBridge1 : q11EdgeS002G002082P00AtanDown = N3.frac (37018919157) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37018919157 : Int) * (37018919157 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1370400375552501590649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G002082P00AtanDown * q11EdgeS002G002082P00AtanDown) = N3.frac (1370400375552501590649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P00AtanDown ^ 2) = (q11EdgeS002G002082P00AtanDown * q11EdgeS002G002082P00AtanDown) := pow_two q11EdgeS002G002082P00AtanDown
  have hBridge8 : (q11EdgeS002G002082P00AtanDown ^ 2) = N3.frac (1370400375552501590649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082P00AtanDown ^ 2)) = N3.frac (-1370400375552501590649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1370400375552501590649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082P00AtanH4 = N3.frac (301110218232750701466013) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f4d25e6f1e9fa753
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-1370400375552501590649 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-124581852322954690059 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G002082P00AtanDown ^ 2)) * q11EdgeS002G002082P00AtanH5) = N3.frac (-124581852322954690059) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-124581852322954690059 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (301110218232750701466013 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G002082P00AtanDown ^ 2)) * q11EdgeS002G002082P00AtanH5)) = N3.frac (301110218232750701466013) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (301110218232750701466013 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (301110218232750701466013 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G002082P00AtanDown ^ 2)) * q11EdgeS002G002082P00AtanH5)) = q11EdgeS002G002082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082P00AtanDown ^ 2) 4 1 q11EdgeS002G002082P00AtanH5 q11EdgeS002G002082P00AtanH4 q11EdgeS002G002082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_04e6f0e1e215f0c9 : q11EdgeS002G002082P00AtanH3 = N3.frac (91022908900621210064204346839817619391719696485) (((7 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G002082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P00AtanH3_exact : hsum (-q11EdgeS002G002082P00AtanDown ^ 2) 3 3 = q11EdgeS002G002082P00AtanH3 := by
  have hBridge1 : q11EdgeS002G002082P00AtanDown = N3.frac (37018919157) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37018919157 : Int) * (37018919157 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1370400375552501590649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G002082P00AtanDown * q11EdgeS002G002082P00AtanDown) = N3.frac (1370400375552501590649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P00AtanDown ^ 2) = (q11EdgeS002G002082P00AtanDown * q11EdgeS002G002082P00AtanDown) := pow_two q11EdgeS002G002082P00AtanDown
  have hBridge8 : (q11EdgeS002G002082P00AtanDown ^ 2) = N3.frac (1370400375552501590649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082P00AtanDown ^ 2)) = N3.frac (-1370400375552501590649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1370400375552501590649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082P00AtanH3 = N3.frac (91022908900621210064204346839817619391719696485) (((7 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_04e6f0e1e215f0c9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082P00AtanH4 = N3.frac (301110218232750701466013) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f4d25e6f1e9fa753
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-1370400375552501590649 : Int) * (301110218232750701466013 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (-45849061794317474789422172135724190968012493 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G002082P00AtanDown ^ 2)) * q11EdgeS002G002082P00AtanH4) = N3.frac (-45849061794317474789422172135724190968012493) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 156 : Nat) : Int) + (-45849061794317474789422172135724190968012493 : Int) * 7) * (((7 * 2 ^ 156 : Nat) : Int) : Int) = (91022908900621210064204346839817619391719696485 : Int) * 7 * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G002082P00AtanDown ^ 2)) * q11EdgeS002G002082P00AtanH4)) = N3.frac (91022908900621210064204346839817619391719696485) (((7 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (91022908900621210064204346839817619391719696485 : Int) * ((7 * 2 ^ 156 : Nat) : Int) = (91022908900621210064204346839817619391719696485 : Int) * ((7 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G002082P00AtanDown ^ 2)) * q11EdgeS002G002082P00AtanH4)) = q11EdgeS002G002082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082P00AtanDown ^ 2) 3 2 q11EdgeS002G002082P00AtanH4 q11EdgeS002G002082P00AtanH3 q11EdgeS002G002082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4ff53160bd713818 : q11EdgeS002G002082P00AtanH2 = N3.frac (192625208567429323818383005896703631670673054845366264634538148295536463) (((35 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G002082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P00AtanH2_exact : hsum (-q11EdgeS002G002082P00AtanDown ^ 2) 2 4 = q11EdgeS002G002082P00AtanH2 := by
  have hBridge1 : q11EdgeS002G002082P00AtanDown = N3.frac (37018919157) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37018919157 : Int) * (37018919157 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1370400375552501590649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G002082P00AtanDown * q11EdgeS002G002082P00AtanDown) = N3.frac (1370400375552501590649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P00AtanDown ^ 2) = (q11EdgeS002G002082P00AtanDown * q11EdgeS002G002082P00AtanDown) := pow_two q11EdgeS002G002082P00AtanDown
  have hBridge8 : (q11EdgeS002G002082P00AtanDown ^ 2) = N3.frac (1370400375552501590649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082P00AtanDown ^ 2)) = N3.frac (-1370400375552501590649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1370400375552501590649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082P00AtanH2 = N3.frac (192625208567429323818383005896703631670673054845366264634538148295536463) (((35 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4ff53160bd713818
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082P00AtanH3 = N3.frac (91022908900621210064204346839817619391719696485) (((7 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_04e6f0e1e215f0c9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-1370400375552501590649 : Int) * (91022908900621210064204346839817619391719696485 : Int) * (((7 * 2 ^ 234 : Nat) : Int) : Int) = (-124737828541292445958031649410616199591599275080911782002505994168765 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((7 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G002082P00AtanDown ^ 2)) * q11EdgeS002G002082P00AtanH3) = N3.frac (-124737828541292445958031649410616199591599275080911782002505994168765) (((7 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 234 : Nat) : Int) + (-124737828541292445958031649410616199591599275080911782002505994168765 : Int) * 5) * (((35 * 2 ^ 234 : Nat) : Int) : Int) = (192625208567429323818383005896703631670673054845366264634538148295536463 : Int) * 5 * ((7 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G002082P00AtanDown ^ 2)) * q11EdgeS002G002082P00AtanH3)) = N3.frac (192625208567429323818383005896703631670673054845366264634538148295536463) (((35 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (192625208567429323818383005896703631670673054845366264634538148295536463 : Int) * ((35 * 2 ^ 234 : Nat) : Int) = (192625208567429323818383005896703631670673054845366264634538148295536463 : Int) * ((35 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G002082P00AtanDown ^ 2)) * q11EdgeS002G002082P00AtanH3)) = q11EdgeS002G002082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082P00AtanDown ^ 2) 2 3 q11EdgeS002G002082P00AtanH3 q11EdgeS002G002082P00AtanH2 q11EdgeS002G002082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c9d30f6cf8d8d8c8 : q11EdgeS002G002082P00AtanH1 = N3.frac (291237556592826873050606448128897414224587336114109818774615067236503319390117564491589009819899) (((105 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G002082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P00AtanH1_exact : hsum (-q11EdgeS002G002082P00AtanDown ^ 2) 1 5 = q11EdgeS002G002082P00AtanH1 := by
  have hBridge1 : q11EdgeS002G002082P00AtanDown = N3.frac (37018919157) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37018919157 : Int) * (37018919157 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1370400375552501590649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G002082P00AtanDown * q11EdgeS002G002082P00AtanDown) = N3.frac (1370400375552501590649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P00AtanDown ^ 2) = (q11EdgeS002G002082P00AtanDown * q11EdgeS002G002082P00AtanDown) := pow_two q11EdgeS002G002082P00AtanDown
  have hBridge8 : (q11EdgeS002G002082P00AtanDown ^ 2) = N3.frac (1370400375552501590649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082P00AtanDown ^ 2)) = N3.frac (-1370400375552501590649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1370400375552501590649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082P00AtanH1 = N3.frac (291237556592826873050606448128897414224587336114109818774615067236503319390117564491589009819899) (((105 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c9d30f6cf8d8d8c8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082P00AtanH2 = N3.frac (192625208567429323818383005896703631670673054845366264634538148295536463) (((35 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4ff53160bd713818
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-1370400375552501590649 : Int) * (192625208567429323818383005896703631670673054845366264634538148295536463 : Int) * (((35 * 2 ^ 312 : Nat) : Int) : Int) = (-263973658161684092279308587157012981250390933946267372194009194313594581318128568954279334487 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((35 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G002082P00AtanDown ^ 2)) * q11EdgeS002G002082P00AtanH2) = N3.frac (-263973658161684092279308587157012981250390933946267372194009194313594581318128568954279334487) (((35 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 312 : Nat) : Int) + (-263973658161684092279308587157012981250390933946267372194009194313594581318128568954279334487 : Int) * 3) * (((105 * 2 ^ 312 : Nat) : Int) : Int) = (291237556592826873050606448128897414224587336114109818774615067236503319390117564491589009819899 : Int) * 3 * ((35 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G002082P00AtanDown ^ 2)) * q11EdgeS002G002082P00AtanH2)) = N3.frac (291237556592826873050606448128897414224587336114109818774615067236503319390117564491589009819899) (((105 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (291237556592826873050606448128897414224587336114109818774615067236503319390117564491589009819899 : Int) * ((105 * 2 ^ 312 : Nat) : Int) = (291237556592826873050606448128897414224587336114109818774615067236503319390117564491589009819899 : Int) * ((105 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G002082P00AtanDown ^ 2)) * q11EdgeS002G002082P00AtanH2)) = q11EdgeS002G002082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082P00AtanDown ^ 2) 1 4 q11EdgeS002G002082P00AtanH2 q11EdgeS002G002082P00AtanH1 q11EdgeS002G002082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1b3337efb28c0181 : q11EdgeS002G002082P00AtanH0 = N3.frac (88127456527613699141367418666095964283893543715585048976014649956821350664403147752796900176823616021750451338783093023) (((35 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G002082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P00AtanH0_exact : hsum (-q11EdgeS002G002082P00AtanDown ^ 2) 0 6 = q11EdgeS002G002082P00AtanH0 := by
  have hBridge1 : q11EdgeS002G002082P00AtanDown = N3.frac (37018919157) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37018919157 : Int) * (37018919157 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1370400375552501590649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G002082P00AtanDown * q11EdgeS002G002082P00AtanDown) = N3.frac (1370400375552501590649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P00AtanDown ^ 2) = (q11EdgeS002G002082P00AtanDown * q11EdgeS002G002082P00AtanDown) := pow_two q11EdgeS002G002082P00AtanDown
  have hBridge8 : (q11EdgeS002G002082P00AtanDown ^ 2) = N3.frac (1370400375552501590649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082P00AtanDown ^ 2)) = N3.frac (-1370400375552501590649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1370400375552501590649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082P00AtanH0 = N3.frac (88127456527613699141367418666095964283893543715585048976014649956821350664403147752796900176823616021750451338783093023) (((35 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1b3337efb28c0181
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082P00AtanH1 = N3.frac (291237556592826873050606448128897414224587336114109818774615067236503319390117564491589009819899) (((105 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c9d30f6cf8d8d8c8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-1370400375552501590649 : Int) * (291237556592826873050606448128897414224587336114109818774615067236503319390117564491589009819899 : Int) * (((35 * 2 ^ 390 : Nat) : Int) : Int) = (-133037352309934294137631158225730639485072250257551560189527268689066103750604016771056234118595013656395359504174817 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((105 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G002082P00AtanDown ^ 2)) * q11EdgeS002G002082P00AtanH1) = N3.frac (-133037352309934294137631158225730639485072250257551560189527268689066103750604016771056234118595013656395359504174817) (((35 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 390 : Nat) : Int) + (-133037352309934294137631158225730639485072250257551560189527268689066103750604016771056234118595013656395359504174817 : Int) * 1) * (((35 * 2 ^ 390 : Nat) : Int) : Int) = (88127456527613699141367418666095964283893543715585048976014649956821350664403147752796900176823616021750451338783093023 : Int) * 1 * ((35 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G002082P00AtanDown ^ 2)) * q11EdgeS002G002082P00AtanH1)) = N3.frac (88127456527613699141367418666095964283893543715585048976014649956821350664403147752796900176823616021750451338783093023) (((35 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (88127456527613699141367418666095964283893543715585048976014649956821350664403147752796900176823616021750451338783093023 : Int) * ((35 * 2 ^ 390 : Nat) : Int) = (88127456527613699141367418666095964283893543715585048976014649956821350664403147752796900176823616021750451338783093023 : Int) * ((35 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G002082P00AtanDown ^ 2)) * q11EdgeS002G002082P00AtanH1)) = q11EdgeS002G002082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082P00AtanDown ^ 2) 0 5 q11EdgeS002G002082P00AtanH1 q11EdgeS002G002082P00AtanH0 q11EdgeS002G002082P00AtanH1_exact hBridge33
theorem q11EdgeS002G002082P00AtanP0_exact : (q11EdgeS002G002082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G002082P00AtanP0 := by
  have hBridge1 : q11EdgeS002G002082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G002082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_345bc4acb50affe8 : q11EdgeS002G002082P00AtanP1 = N3.frac (1370400375552501590649) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G002082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P00AtanP1_exact : (q11EdgeS002G002082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G002082P00AtanP1 := by
  have hBridge1 : q11EdgeS002G002082P00AtanP1 = N3.frac (1370400375552501590649) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_345bc4acb50affe8
  have hBridge2 : q11EdgeS002G002082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G002082P00AtanDown = N3.frac (37018919157) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37018919157 : Int) * (37018919157 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1370400375552501590649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G002082P00AtanDown * q11EdgeS002G002082P00AtanDown) = N3.frac (1370400375552501590649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P00AtanDown ^ 2) = (q11EdgeS002G002082P00AtanDown * q11EdgeS002G002082P00AtanDown) := pow_two q11EdgeS002G002082P00AtanDown
  have hBridge10 : (q11EdgeS002G002082P00AtanDown ^ 2) = N3.frac (1370400375552501590649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1370400375552501590649 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1370400375552501590649 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082P00AtanP0 * (q11EdgeS002G002082P00AtanDown ^ 2)) = N3.frac (1370400375552501590649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1370400375552501590649 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1370400375552501590649 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082P00AtanP0 * (q11EdgeS002G002082P00AtanDown ^ 2)) = q11EdgeS002G002082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P00AtanDown ^ 2) 0 q11EdgeS002G002082P00AtanP0 q11EdgeS002G002082P00AtanP1 q11EdgeS002G002082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_62d080180f056afe : q11EdgeS002G002082P00AtanP2 = N3.frac (1877997189314437399332230194419675164241201) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G002082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P00AtanP2_exact : (q11EdgeS002G002082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G002082P00AtanP2 := by
  have hBridge1 : q11EdgeS002G002082P00AtanP2 = N3.frac (1877997189314437399332230194419675164241201) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_62d080180f056afe
  have hBridge2 : q11EdgeS002G002082P00AtanP1 = N3.frac (1370400375552501590649) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_345bc4acb50affe8
  have hBridge3 : q11EdgeS002G002082P00AtanDown = N3.frac (37018919157) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37018919157 : Int) * (37018919157 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1370400375552501590649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G002082P00AtanDown * q11EdgeS002G002082P00AtanDown) = N3.frac (1370400375552501590649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P00AtanDown ^ 2) = (q11EdgeS002G002082P00AtanDown * q11EdgeS002G002082P00AtanDown) := pow_two q11EdgeS002G002082P00AtanDown
  have hBridge10 : (q11EdgeS002G002082P00AtanDown ^ 2) = N3.frac (1370400375552501590649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1370400375552501590649 : Int) * (1370400375552501590649 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1877997189314437399332230194419675164241201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082P00AtanP1 * (q11EdgeS002G002082P00AtanDown ^ 2)) = N3.frac (1877997189314437399332230194419675164241201) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1877997189314437399332230194419675164241201 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1877997189314437399332230194419675164241201 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082P00AtanP1 * (q11EdgeS002G002082P00AtanDown ^ 2)) = q11EdgeS002G002082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P00AtanDown ^ 2) 1 q11EdgeS002G002082P00AtanP1 q11EdgeS002G002082P00AtanP2 q11EdgeS002G002082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8d0b6d0aa78a1115 : q11EdgeS002G002082P00AtanP3 = N3.frac (2573608053523047439289490856970637745283825492555518877602129449) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G002082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P00AtanP3_exact : (q11EdgeS002G002082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G002082P00AtanP3 := by
  have hBridge1 : q11EdgeS002G002082P00AtanP3 = N3.frac (2573608053523047439289490856970637745283825492555518877602129449) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8d0b6d0aa78a1115
  have hBridge2 : q11EdgeS002G002082P00AtanP2 = N3.frac (1877997189314437399332230194419675164241201) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_62d080180f056afe
  have hBridge3 : q11EdgeS002G002082P00AtanDown = N3.frac (37018919157) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37018919157 : Int) * (37018919157 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1370400375552501590649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G002082P00AtanDown * q11EdgeS002G002082P00AtanDown) = N3.frac (1370400375552501590649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P00AtanDown ^ 2) = (q11EdgeS002G002082P00AtanDown * q11EdgeS002G002082P00AtanDown) := pow_two q11EdgeS002G002082P00AtanDown
  have hBridge10 : (q11EdgeS002G002082P00AtanDown ^ 2) = N3.frac (1370400375552501590649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1877997189314437399332230194419675164241201 : Int) * (1370400375552501590649 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (2573608053523047439289490856970637745283825492555518877602129449 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082P00AtanP2 * (q11EdgeS002G002082P00AtanDown ^ 2)) = N3.frac (2573608053523047439289490856970637745283825492555518877602129449) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2573608053523047439289490856970637745283825492555518877602129449 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (2573608053523047439289490856970637745283825492555518877602129449 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082P00AtanP2 * (q11EdgeS002G002082P00AtanDown ^ 2)) = q11EdgeS002G002082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P00AtanDown ^ 2) 2 q11EdgeS002G002082P00AtanP2 q11EdgeS002G002082P00AtanP3 q11EdgeS002G002082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_195e95c61e836a97 : q11EdgeS002G002082P00AtanP4 = N3.frac (3526873443072926825223668442540963286991728440189915260794197385526867034522105922401) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G002082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P00AtanP4_exact : (q11EdgeS002G002082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G002082P00AtanP4 := by
  have hBridge1 : q11EdgeS002G002082P00AtanP4 = N3.frac (3526873443072926825223668442540963286991728440189915260794197385526867034522105922401) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_195e95c61e836a97
  have hBridge2 : q11EdgeS002G002082P00AtanP3 = N3.frac (2573608053523047439289490856970637745283825492555518877602129449) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8d0b6d0aa78a1115
  have hBridge3 : q11EdgeS002G002082P00AtanDown = N3.frac (37018919157) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37018919157 : Int) * (37018919157 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1370400375552501590649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G002082P00AtanDown * q11EdgeS002G002082P00AtanDown) = N3.frac (1370400375552501590649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P00AtanDown ^ 2) = (q11EdgeS002G002082P00AtanDown * q11EdgeS002G002082P00AtanDown) := pow_two q11EdgeS002G002082P00AtanDown
  have hBridge10 : (q11EdgeS002G002082P00AtanDown ^ 2) = N3.frac (1370400375552501590649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2573608053523047439289490856970637745283825492555518877602129449 : Int) * (1370400375552501590649 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (3526873443072926825223668442540963286991728440189915260794197385526867034522105922401 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082P00AtanP3 * (q11EdgeS002G002082P00AtanDown ^ 2)) = N3.frac (3526873443072926825223668442540963286991728440189915260794197385526867034522105922401) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3526873443072926825223668442540963286991728440189915260794197385526867034522105922401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (3526873443072926825223668442540963286991728440189915260794197385526867034522105922401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082P00AtanP3 * (q11EdgeS002G002082P00AtanDown ^ 2)) = q11EdgeS002G002082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P00AtanDown ^ 2) 3 q11EdgeS002G002082P00AtanP3 q11EdgeS002G002082P00AtanP4 q11EdgeS002G002082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f8326c8e42840db9 : q11EdgeS002G002082P00AtanP5 = N3.frac (4833228690913283260949582113977860471061563951738066397921370736187351879217103029347036418054815861228249) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G002082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P00AtanP5_exact : (q11EdgeS002G002082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G002082P00AtanP5 := by
  have hBridge1 : q11EdgeS002G002082P00AtanP5 = N3.frac (4833228690913283260949582113977860471061563951738066397921370736187351879217103029347036418054815861228249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f8326c8e42840db9
  have hBridge2 : q11EdgeS002G002082P00AtanP4 = N3.frac (3526873443072926825223668442540963286991728440189915260794197385526867034522105922401) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_195e95c61e836a97
  have hBridge3 : q11EdgeS002G002082P00AtanDown = N3.frac (37018919157) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37018919157 : Int) * (37018919157 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1370400375552501590649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G002082P00AtanDown * q11EdgeS002G002082P00AtanDown) = N3.frac (1370400375552501590649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P00AtanDown ^ 2) = (q11EdgeS002G002082P00AtanDown * q11EdgeS002G002082P00AtanDown) := pow_two q11EdgeS002G002082P00AtanDown
  have hBridge10 : (q11EdgeS002G002082P00AtanDown ^ 2) = N3.frac (1370400375552501590649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3526873443072926825223668442540963286991728440189915260794197385526867034522105922401 : Int) * (1370400375552501590649 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (4833228690913283260949582113977860471061563951738066397921370736187351879217103029347036418054815861228249 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082P00AtanP4 * (q11EdgeS002G002082P00AtanDown ^ 2)) = N3.frac (4833228690913283260949582113977860471061563951738066397921370736187351879217103029347036418054815861228249) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4833228690913283260949582113977860471061563951738066397921370736187351879217103029347036418054815861228249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (4833228690913283260949582113977860471061563951738066397921370736187351879217103029347036418054815861228249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082P00AtanP4 * (q11EdgeS002G002082P00AtanDown ^ 2)) = q11EdgeS002G002082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P00AtanDown ^ 2) 4 q11EdgeS002G002082P00AtanP4 q11EdgeS002G002082P00AtanP5 q11EdgeS002G002082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_26cc7891d3170e7e : q11EdgeS002G002082P00AtanP6 = N3.frac (6623458413158689012986503159286302595405051814579622610427265630440308204510024756773343460960930575592557495996777419353043601) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G002082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P00AtanP6_exact : (q11EdgeS002G002082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G002082P00AtanP6 := by
  have hBridge1 : q11EdgeS002G002082P00AtanP6 = N3.frac (6623458413158689012986503159286302595405051814579622610427265630440308204510024756773343460960930575592557495996777419353043601) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_26cc7891d3170e7e
  have hBridge2 : q11EdgeS002G002082P00AtanP5 = N3.frac (4833228690913283260949582113977860471061563951738066397921370736187351879217103029347036418054815861228249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f8326c8e42840db9
  have hBridge3 : q11EdgeS002G002082P00AtanDown = N3.frac (37018919157) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37018919157 : Int) * (37018919157 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1370400375552501590649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G002082P00AtanDown * q11EdgeS002G002082P00AtanDown) = N3.frac (1370400375552501590649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P00AtanDown ^ 2) = (q11EdgeS002G002082P00AtanDown * q11EdgeS002G002082P00AtanDown) := pow_two q11EdgeS002G002082P00AtanDown
  have hBridge10 : (q11EdgeS002G002082P00AtanDown ^ 2) = N3.frac (1370400375552501590649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4833228690913283260949582113977860471061563951738066397921370736187351879217103029347036418054815861228249 : Int) * (1370400375552501590649 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (6623458413158689012986503159286302595405051814579622610427265630440308204510024756773343460960930575592557495996777419353043601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082P00AtanP5 * (q11EdgeS002G002082P00AtanDown ^ 2)) = N3.frac (6623458413158689012986503159286302595405051814579622610427265630440308204510024756773343460960930575592557495996777419353043601) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6623458413158689012986503159286302595405051814579622610427265630440308204510024756773343460960930575592557495996777419353043601 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (6623458413158689012986503159286302595405051814579622610427265630440308204510024756773343460960930575592557495996777419353043601 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082P00AtanP5 * (q11EdgeS002G002082P00AtanDown ^ 2)) = q11EdgeS002G002082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P00AtanDown ^ 2) 5 q11EdgeS002G002082P00AtanP5 q11EdgeS002G002082P00AtanP6 q11EdgeS002G002082P00AtanP5_exact hBridge19
def q11EdgeS002G002082P00AtanSeries : QI := ⟨((12817932628492932677340088507859978979214380362558104608307893841228373699946848596375764412949795103463560366726992701429126949997697440826996611774388497 : Rat) / (455 * 2 ^ 507)), ((12817932628666337974462086352142637214486675049883953254409364211663540728048809374828616709923146932119304181114836718676756279794376539660069843783935727 : Rat) / (455 * 2 ^ 507))⟩
def q11EdgeS002G002082P00AtanShifted : QI := ⟨((12817932628492932677340088507859978979214380362558104608307893841228373699946848596375764412949795103463560366726992701429126949997697440826996611774388497 : Rat) / (455 * 2 ^ 507)), ((12817932628666337974462086352142637214486675049883953254409364211663540728048809374828616709923146932119304181114836718676756279794376539660069843783935727 : Rat) / (455 * 2 ^ 507))⟩
def q11EdgeS002G002082P00AtanPositive : QI := ⟨((5467266907777009561498941227846548088273230113770139024119875035370000092724036397304146228900767675770294348080352460629259846251673419970646465879116153048632977660429 : Rat) / (8678436279296875 * 2 ^ 507)), ((5467266907780317005081003170696699431577294588391760070552884307644835822223843664013329854283885219163195808065573318398462413012969207620010122821783333233133276489203 : Rat) / (8678436279296875 * 2 ^ 507))⟩
def q11EdgeS002G002082P00AtanValue : QI := ⟨((1653182587035 : Rat) / 1099511627776), ((1653182587037 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f687af7c7eb303bb : q11EdgeS002G002082P00AtanSeries.lo = N3.frac (12817932628492932677340088507859978979214380362558104608307893841228373699946848596375764412949795103463560366726992701429126949997697440826996611774388497) (((455 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G002082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0c5283975b1296aa : q11EdgeS002G002082P00AtanSeries.hi = N3.frac (12817932628666337974462086352142637214486675049883953254409364211663540728048809374828616709923146932119304181114836718676756279794376539660069843783935727) (((455 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G002082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P00AtanSeries_exact : atser q11EdgeS002G002082P00AtanRatio = q11EdgeS002G002082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G002082P00AtanRatio q11EdgeS002G002082P00AtanDown q11EdgeS002G002082P00AtanUp q11EdgeS002G002082P00AtanH0 q11EdgeS002G002082P00AtanP6 q11EdgeS002G002082P00AtanSeries
    q11EdgeS002G002082P00AtanDown_exact q11EdgeS002G002082P00AtanUp_exact q11EdgeS002G002082P00AtanH0_exact q11EdgeS002G002082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082P00AtanDown = N3.frac (37018919157) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G002082P00AtanUp = N3.frac (74037838315) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G002082P00AtanH0 = N3.frac (88127456527613699141367418666095964283893543715585048976014649956821350664403147752796900176823616021750451338783093023) (((35 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1b3337efb28c0181
  have hBridge7 : q11EdgeS002G002082P00AtanP6 = N3.frac (6623458413158689012986503159286302595405051814579622610427265630440308204510024756773343460960930575592557495996777419353043601) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_26cc7891d3170e7e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (37018919157 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37018919157 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G002082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (37018919157 : Int) * (88127456527613699141367418666095964283893543715585048976014649956821350664403147752796900176823616021750451338783093023 : Int) * (((35 * 2 ^ 429 : Nat) : Int) : Int) = (3262383188707763466640000786033979278629414492001488329000971958799223120937088364317114668286032446557589911738673739376847741611 : Int) * 549755813888 * ((35 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G002082P00AtanDown * q11EdgeS002G002082P00AtanH0) = N3.frac (3262383188707763466640000786033979278629414492001488329000971958799223120937088364317114668286032446557589911738673739376847741611) (((35 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (37018919157 : Int) * (6623458413158689012986503159286302595405051814579622610427265630440308204510024756773343460960930575592557495996777419353043601 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (245193271536473013583851483585744729596738892793319203354976251601834407736920429267060989753907274513350363315179054419553408307315164357 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G002082P00AtanDown * q11EdgeS002G002082P00AtanP6) = N3.frac (245193271536473013583851483585744729596738892793319203354976251601834407736920429267060989753907274513350363315179054419553408307315164357) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (245193271536473013583851483585744729596738892793319203354976251601834407736920429267060989753907274513350363315179054419553408307315164357 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (245193271536473013583851483585744729596738892793319203354976251601834407736920429267060989753907274513350363315179054419553408307315164357 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G002082P00AtanDown * q11EdgeS002G002082P00AtanP6) / (13 : Rat)) = N3.frac (245193271536473013583851483585744729596738892793319203354976251601834407736920429267060989753907274513350363315179054419553408307315164357) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((35 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : ((3262383188707763466640000786033979278629414492001488329000971958799223120937088364317114668286032446557589911738673739376847741611 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (245193271536473013583851483585744729596738892793319203354976251601834407736920429267060989753907274513350363315179054419553408307315164357 : Int) * ((35 * 2 ^ 429 : Nat) : Int)) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (12817932628492932677340088507859978979214380362558104608307893841228373699946848596375764412949795103463560366726992701429126949997697440826996611774388497 : Int) * ((35 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G002082P00AtanDown * q11EdgeS002G002082P00AtanH0) - ((q11EdgeS002G002082P00AtanDown * q11EdgeS002G002082P00AtanP6) / (13 : Rat))) = N3.frac (12817932628492932677340088507859978979214380362558104608307893841228373699946848596375764412949795103463560366726992701429126949997697440826996611774388497) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((35 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt37 : ((3262383188707763466640000786033979278629414492001488329000971958799223120937088364317114668286032446557589911738673739376847741611 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (245193271536473013583851483585744729596738892793319203354976251601834407736920429267060989753907274513350363315179054419553408307315164357 : Int) * ((35 * 2 ^ 429 : Nat) : Int)) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (12817932628492949840869096060970929848818231364689176380030389373572608548284460724784305997379843797732843140236208635954559012531506809565578123835893487 : Int) * ((35 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G002082P00AtanDown * q11EdgeS002G002082P00AtanH0) + ((q11EdgeS002G002082P00AtanDown * q11EdgeS002G002082P00AtanP6) / (13 : Rat))) = N3.frac (12817932628492949840869096060970929848818231364689176380030389373572608548284460724784305997379843797732843140236208635954559012531506809565578123835893487) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((74037838315 : Int) * 549755813888 - (37018919157 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G002082P00AtanUp - q11EdgeS002G002082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt47 : ((12817932628492949840869096060970929848818231364689176380030389373572608548284460724784305997379843797732843140236208635954559012531506809565578123835893487 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 507 : Nat) : Int)) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (12817932628666337974462086352142637214486675049883953254409364211663540728048809374828616709923146932119304181114836718676756279794376539660069843783935727 : Int) * ((455 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G002082P00AtanDown * q11EdgeS002G002082P00AtanH0) + ((q11EdgeS002G002082P00AtanDown * q11EdgeS002G002082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G002082P00AtanUp - q11EdgeS002G002082P00AtanDown)) = N3.frac (12817932628666337974462086352142637214486675049883953254409364211663540728048809374828616709923146932119304181114836718676756279794376539660069843783935727) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G002082P00AtanSeries.lo = N3.frac (12817932628492932677340088507859978979214380362558104608307893841228373699946848596375764412949795103463560366726992701429126949997697440826996611774388497) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f687af7c7eb303bb
  have hBridge52 : q11EdgeS002G002082P00AtanSeries.hi = N3.frac (12817932628666337974462086352142637214486675049883953254409364211663540728048809374828616709923146932119304181114836718676756279794376539660069843783935727) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0c5283975b1296aa
  have hInt53 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt54 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (12817932628492932677340088507859978979214380362558104608307893841228373699946848596375764412949795103463560366726992701429126949997697440826996611774388497 : Int) * ((455 * 2 ^ 507 : Nat) : Int) = (12817932628492932677340088507859978979214380362558104608307893841228373699946848596375764412949795103463560366726992701429126949997697440826996611774388497 : Int) * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G002082P00AtanDown * q11EdgeS002G002082P00AtanH0) - ((q11EdgeS002G002082P00AtanDown * q11EdgeS002G002082P00AtanP6) / (13 : Rat))) = q11EdgeS002G002082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt58 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (12817932628666337974462086352142637214486675049883953254409364211663540728048809374828616709923146932119304181114836718676756279794376539660069843783935727 : Int) * ((455 * 2 ^ 507 : Nat) : Int) = (12817932628666337974462086352142637214486675049883953254409364211663540728048809374828616709923146932119304181114836718676756279794376539660069843783935727 : Int) * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G002082P00AtanDown * q11EdgeS002G002082P00AtanH0) + ((q11EdgeS002G002082P00AtanDown * q11EdgeS002G002082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G002082P00AtanUp - q11EdgeS002G002082P00AtanDown)) = q11EdgeS002G002082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8d39ae03ddbd306a : q11EdgeS002G002082P00AtanShifted.lo = N3.frac (12817932628492932677340088507859978979214380362558104608307893841228373699946848596375764412949795103463560366726992701429126949997697440826996611774388497) (((455 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G002082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2635dd282a89e06a : q11EdgeS002G002082P00AtanShifted.hi = N3.frac (12817932628666337974462086352142637214486675049883953254409364211663540728048809374828616709923146932119304181114836718676756279794376539660069843783935727) (((455 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G002082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P00AtanShifted_exact : atanS q11EdgeS002G002082P00AtanReduced = q11EdgeS002G002082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G002082P00AtanReduced q11EdgeS002G002082P00AtanRatio q11EdgeS002G002082P00AtanIndex q11EdgeS002G002082P00AtanSeries q11EdgeS002G002082P00AtanShifted
    q11EdgeS002G002082P00AtanIndex_exact q11EdgeS002G002082P00AtanRatio_exact q11EdgeS002G002082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082P00AtanSeries.lo = N3.frac (12817932628492932677340088507859978979214380362558104608307893841228373699946848596375764412949795103463560366726992701429126949997697440826996611774388497) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f687af7c7eb303bb
  have hBridge5 : q11EdgeS002G002082P00AtanSeries.hi = N3.frac (12817932628666337974462086352142637214486675049883953254409364211663540728048809374828616709923146932119304181114836718676756279794376539660069843783935727) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0c5283975b1296aa
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt8 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt9 : ((0 : Int) * ((455 * 2 ^ 507 : Nat) : Int) + (12817932628492932677340088507859978979214380362558104608307893841228373699946848596375764412949795103463560366726992701429126949997697440826996611774388497 : Int) * 1) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (12817932628492932677340088507859978979214380362558104608307893841228373699946848596375764412949795103463560366726992701429126949997697440826996611774388497 : Int) * 1 * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G002082P00AtanSeries.lo) = N3.frac (12817932628492932677340088507859978979214380362558104608307893841228373699946848596375764412949795103463560366726992701429126949997697440826996611774388497) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt13 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt14 : ((0 : Int) * ((455 * 2 ^ 507 : Nat) : Int) + (12817932628666337974462086352142637214486675049883953254409364211663540728048809374828616709923146932119304181114836718676756279794376539660069843783935727 : Int) * 1) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (12817932628666337974462086352142637214486675049883953254409364211663540728048809374828616709923146932119304181114836718676756279794376539660069843783935727 : Int) * 1 * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G002082P00AtanSeries.hi) = N3.frac (12817932628666337974462086352142637214486675049883953254409364211663540728048809374828616709923146932119304181114836718676756279794376539660069843783935727) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G002082P00AtanShifted.lo = N3.frac (12817932628492932677340088507859978979214380362558104608307893841228373699946848596375764412949795103463560366726992701429126949997697440826996611774388497) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8d39ae03ddbd306a
  have hBridge17 : q11EdgeS002G002082P00AtanShifted.hi = N3.frac (12817932628666337974462086352142637214486675049883953254409364211663540728048809374828616709923146932119304181114836718676756279794376539660069843783935727) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2635dd282a89e06a
  have hInt18 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt19 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt20 : (12817932628492932677340088507859978979214380362558104608307893841228373699946848596375764412949795103463560366726992701429126949997697440826996611774388497 : Int) * ((455 * 2 ^ 507 : Nat) : Int) = (12817932628492932677340088507859978979214380362558104608307893841228373699946848596375764412949795103463560366726992701429126949997697440826996611774388497 : Int) * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G002082P00AtanSeries.lo) = q11EdgeS002G002082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt23 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt24 : (12817932628666337974462086352142637214486675049883953254409364211663540728048809374828616709923146932119304181114836718676756279794376539660069843783935727 : Int) * ((455 * 2 ^ 507 : Nat) : Int) = (12817932628666337974462086352142637214486675049883953254409364211663540728048809374828616709923146932119304181114836718676756279794376539660069843783935727 : Int) * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G002082P00AtanSeries.hi) = q11EdgeS002G002082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G002082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_1ff7368a911dda04 : q11EdgeS002G002082P00AtanPositive.lo = N3.frac (5467266907777009561498941227846548088273230113770139024119875035370000092724036397304146228900767675770294348080352460629259846251673419970646465879116153048632977660429) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G002082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d63491a2810ff292 : q11EdgeS002G002082P00AtanPositive.hi = N3.frac (5467266907780317005081003170696699431577294588391760070552884307644835822223843664013329854283885219163195808065573318398462413012969207620010122821783333233133276489203) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G002082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P00AtanPositive_exact : atanP q11EdgeS002G002082P00AtanMagnitude = q11EdgeS002G002082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G002082P00AtanMagnitude q11EdgeS002G002082P00AtanReduced q11EdgeS002G002082P00AtanShifted q11EdgeS002G002082P00AtanPositive
    q11EdgeS002G002082P00AtanReduced_exact q11EdgeS002G002082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082P00AtanMagnitude = N3.frac (430958667117525674919) (29019473110000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (29019473110000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29019473109999999999 rfl
  have hInt7 : (1 : Int) * 29019473110000000000 < (430958667117525674919 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 401939194007525674918 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G002082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G002082P00AtanShifted.lo = N3.frac (12817932628492932677340088507859978979214380362558104608307893841228373699946848596375764412949795103463560366726992701429126949997697440826996611774388497) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8d39ae03ddbd306a
  have hBridge24 : q11EdgeS002G002082P00AtanShifted.hi = N3.frac (12817932628666337974462086352142637214486675049883953254409364211663540728048809374828616709923146932119304181114836718676756279794376539660069843783935727) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2635dd282a89e06a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt33 : ((157079632679489661923 : Int) * ((455 * 2 ^ 507 : Nat) : Int) - (12817932628666337974462086352142637214486675049883953254409364211663540728048809374828616709923146932119304181114836718676756279794376539660069843783935727 : Int) * 100000000000000000000) * (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) = (5467266907777009561498941227846548088273230113770139024119875035370000092724036397304146228900767675770294348080352460629259846251673419970646465879116153048632977660429 : Int) * 100000000000000000000 * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G002082P00AtanShifted.hi) = N3.frac (5467266907777009561498941227846548088273230113770139024119875035370000092724036397304146228900767675770294348080352460629259846251673419970646465879116153048632977660429) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt42 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt43 : ((314159265358979323847 : Int) * ((455 * 2 ^ 507 : Nat) : Int) - (12817932628492932677340088507859978979214380362558104608307893841228373699946848596375764412949795103463560366726992701429126949997697440826996611774388497 : Int) * 200000000000000000000) * (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) = (5467266907780317005081003170696699431577294588391760070552884307644835822223843664013329854283885219163195808065573318398462413012969207620010122821783333233133276489203 : Int) * 200000000000000000000 * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G002082P00AtanShifted.lo) = N3.frac (5467266907780317005081003170696699431577294588391760070552884307644835822223843664013329854283885219163195808065573318398462413012969207620010122821783333233133276489203) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G002082P00AtanPositive.lo = N3.frac (5467266907777009561498941227846548088273230113770139024119875035370000092724036397304146228900767675770294348080352460629259846251673419970646465879116153048632977660429) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1ff7368a911dda04
  have hBridge46 : q11EdgeS002G002082P00AtanPositive.hi = N3.frac (5467266907780317005081003170696699431577294588391760070552884307644835822223843664013329854283885219163195808065573318398462413012969207620010122821783333233133276489203) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d63491a2810ff292
  have hInt47 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt48 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt49 : (5467266907777009561498941227846548088273230113770139024119875035370000092724036397304146228900767675770294348080352460629259846251673419970646465879116153048632977660429 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) = (5467266907777009561498941227846548088273230113770139024119875035370000092724036397304146228900767675770294348080352460629259846251673419970646465879116153048632977660429 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G002082P00AtanShifted.hi) = q11EdgeS002G002082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt52 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt53 : (5467266907780317005081003170696699431577294588391760070552884307644835822223843664013329854283885219163195808065573318398462413012969207620010122821783333233133276489203 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) = (5467266907780317005081003170696699431577294588391760070552884307644835822223843664013329854283885219163195808065573318398462413012969207620010122821783333233133276489203 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G002082P00AtanShifted.lo) = q11EdgeS002G002082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G002082P00AtanValue_exact : atanI q11EdgeS002G002082P00AtanArgument = q11EdgeS002G002082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G002082P00AtanArgument q11EdgeS002G002082P00AtanMagnitude q11EdgeS002G002082P00AtanPositive q11EdgeS002G002082P00AtanValue
    q11EdgeS002G002082P00AtanMagnitude_exact q11EdgeS002G002082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082P00AtanArgument = N3.frac (430958667117525674919) (29019473110000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (29019473110000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29019473109999999999 rfl
  have hInt7 : (0 : Int) * 29019473110000000000 ≤ (430958667117525674919 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 430958667117525674919 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G002082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G002082P00AtanPositive.lo = N3.frac (5467266907777009561498941227846548088273230113770139024119875035370000092724036397304146228900767675770294348080352460629259846251673419970646465879116153048632977660429) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1ff7368a911dda04
  have hBridge10 : q11EdgeS002G002082P00AtanPositive.hi = N3.frac (5467266907780317005081003170696699431577294588391760070552884307644835822223843664013329854283885219163195808065573318398462413012969207620010122821783333233133276489203) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d63491a2810ff292
  have hInt11 : 0 < ((8678436279296875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt12 : (1653182587035 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) ≤ (5467266907777009561498941227846548088273230113770139024119875035370000092724036397304146228900767675770294348080352460629259846251673419970646465879116153048632977660429 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 616554237202754128809859124018092355764261149759666637485279426830838189837970551522192920807369979485111181137303701673084219363810578302690969909590159012133972475904 rfl
  have hInt13 : (5467266907777009561498941227846548088273230113770139024119875035370000092724036397304146228900767675770294348080352460629259846251673419970646465879116153048632977660429 : Int) * 1099511627776 < ((1653182587035 : Int)+1) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3019658474205313622303425329244987757171705966816491759035466599740794811539292442793939628040985468521855228232910732675533582707424416422075827095209840987866027524095 rfl
  have hBridge14 : (rdn q11EdgeS002G002082P00AtanPositive.lo) = N3.frac (1653182587035) 1099511627776 := root129_rdn_cert (1653182587035 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((8678436279296875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt16 : ((1653182587037 : Int)-1) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) < (5467266907780317005081003170696699431577294588391760070552884307644835822223843664013329854283885219163195808065573318398462413012969207620010122821783333233133276489203 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 616914202484897395327562994959940850901092480562011737970352785596715286148570310282622137430412723395259000449979568514110330656446759185958964576605729395861018902527 rfl
  have hInt17 : (5467266907780317005081003170696699431577294588391760070552884307644835822223843664013329854283885219163195808065573318398462413012969207620010122821783333233133276489203 : Int) * 1099511627776 ≤ (1653182587037 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3019298508923170355785721458303139262034874636014146658550393240974917715228692684033510411417942724611707408920234865834507471414788235538807832428194270604138981097472 rfl
  have hBridge18 : (rup q11EdgeS002G002082P00AtanPositive.hi) = N3.frac (1653182587037) 1099511627776 := root129_rup_cert (1653182587037 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G002082P00AtanValue.lo = N3.frac (1653182587035) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G002082P00AtanValue.hi = N3.frac (1653182587037) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1653182587035 : Int) * 1099511627776 = (1653182587035 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G002082P00AtanPositive.lo) = q11EdgeS002G002082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1653182587037 : Int) * 1099511627776 = (1653182587037 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G002082P00AtanPositive.hi) = q11EdgeS002G002082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G002082P00 : EV := ⟨⟨((-9793279295 : Rat) / 34359738368), ((-313384937437 : Rat) / 1099511627776)⟩, ⟨((1684342336103 : Rat) / 2199023255552), ((1684342336105 : Rat) / 2199023255552)⟩, ⟨((1653182587035 : Rat) / 1099511627776), ((1653182587037 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G002082P00AtU_exact : edge q11EdgeS002G002082P00U q11EdgeS002G002082Y = q11EdgeS002G002082P00 := by
  refine q11Edge082_exact q11EdgeS002G002082P00U q11EdgeS002G002082Y q11EdgeS002G002082P00LogArgument q11EdgeS002G002082P00AtanArgument q11EdgeS002G002082P00LogValue q11EdgeS002G002082P00AtanValue q11EdgeS002G002082P00
    q11EdgeS002G002082P00LogArgument_exact q11EdgeS002G002082P00AtanArgument_exact q11EdgeS002G002082P00LogValue_exact q11EdgeS002G002082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082P00U = N3.frac (430958667117525674919) (200802930740815405000) := rfl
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
  have hInt18 : (0 : Int) * 200802930740815405000 ≤ (430958667117525674919 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 430958667117525674919 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G002082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40160586148163081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40160586148163080 rfl
  have hInt22 : (0 : Int) * 40160586148163081 ≤ (5803894622000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5803894622000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G002082P00LogValue.lo = N3.frac (1684342336103) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G002082P00LogValue.hi = N3.frac (1684342336105) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1684342336103 : Int) * (2199023255552 : Int) = (1684342336103 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P00LogValue.lo) = N3.frac (1684342336103) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1684342336105 : Int) * (2199023255552 : Int) = (1684342336105 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P00LogValue.hi) = N3.frac (1684342336105) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G002082P00AtanValue.lo = N3.frac (1653182587035) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G002082P00AtanValue.hi = N3.frac (1653182587037) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1684342336103 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-514680919449 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P00LogValue.lo) - (1 : Rat)) = N3.frac (-514680919449) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (441570314482050671026173378560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (430958667117525674919 : Int) * (-514680919449 : Int) * (441570314482050671026173378560000 : Int) = (-221806203036563636909175198599631 : Int) * 200802930740815405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G002082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P00LogValue.lo) - (1 : Rat))) = N3.frac (-221806203036563636909175198599631) (441570314482050671026173378560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40160586148163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (344976808189102086739197952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5803894622000000 : Int) * (1653182587035 : Int) * (344976808189102086739197952 : Int) = (74960136922472526763828125 : Int) * 40160586148163081 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G002082Y * q11EdgeS002G002082P00AtanValue.lo) = N3.frac (74960136922472526763828125) (344976808189102086739197952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (441570314482050671026173378560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (344976808189102086739197952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (441570314482050671026173378560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-221806203036563636909175198599631 : Int) * 344976808189102086739197952 + (74960136922472526763828125 : Int) * 441570314482050671026173378560000) * (441570314482050671026173378560000 : Int) = (-125857227775798802651475198599631 : Int) * 441570314482050671026173378560000 * 344976808189102086739197952 := rfl
  have hBridge57 : ((q11EdgeS002G002082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082P00AtanValue.lo)) = N3.frac (-125857227775798802651475198599631) (441570314482050671026173378560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1684342336105 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-514680919447 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P00LogValue.hi) - (1 : Rat)) = N3.frac (-514680919447) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (441570314482050671026173378560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (430958667117525674919 : Int) * (-514680919447 : Int) * (441570314482050671026173378560000 : Int) = (-221806203035701719574940147249793 : Int) * 200802930740815405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G002082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P00LogValue.hi) - (1 : Rat))) = N3.frac (-221806203035701719574940147249793) (441570314482050671026173378560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40160586148163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (344976808189102086739197952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5803894622000000 : Int) * (1653182587037 : Int) * (344976808189102086739197952 : Int) = (74960136922563212617296875 : Int) * 40160586148163081 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G002082Y * q11EdgeS002G002082P00AtanValue.hi) = N3.frac (74960136922563212617296875) (344976808189102086739197952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (441570314482050671026173378560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (344976808189102086739197952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (441570314482050671026173378560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-221806203035701719574940147249793 : Int) * 344976808189102086739197952 + (74960136922563212617296875 : Int) * 441570314482050671026173378560000) * (441570314482050671026173378560000 : Int) = (-125857227774820807424800147249793 : Int) * 441570314482050671026173378560000 * 344976808189102086739197952 := rfl
  have hBridge77 : ((q11EdgeS002G002082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082P00AtanValue.hi)) = N3.frac (-125857227774820807424800147249793) (441570314482050671026173378560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (441570314482050671026173378560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-313384937440 : Int) * 441570314482050671026173378560000 ≤ (-125857227775798802651475198599631 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 175234060452084422645880763449344 rfl
  have hInt80 : (-125857227775798802651475198599631 : Int) * 1099511627776 < ((-313384937440 : Int)+1) * 441570314482050671026173378560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 266336254029966248380292615110655 rfl
  have hBridge81 : (rdn ((q11EdgeS002G002082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082P00AtanValue.lo))) = N3.frac (-313384937440) 1099511627776 := root129_rdn_cert (-313384937440 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (441570314482050671026173378560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-313384937437 : Int)-1) * 441570314482050671026173378560000 < (-125857227774820807424800147249793 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 367410555126626886462299420229631 rfl
  have hInt84 : (-125857227774820807424800147249793 : Int) * 1099511627776 ≤ (-313384937437 : Int) * 441570314482050671026173378560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74159759355423784563873958330368 rfl
  have hBridge85 : (rup ((q11EdgeS002G002082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082P00AtanValue.hi))) = N3.frac (-313384937437) 1099511627776 := root129_rup_cert (-313384937437 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G002082P00.g.lo = N3.frac (-9793279295) (34359738368) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-313384937440 : Int) * 34359738368 = (-9793279295 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G002082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082P00AtanValue.lo))) = q11EdgeS002G002082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G002082P00.g.hi = N3.frac (-313384937437) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-313384937437 : Int) * 1099511627776 = (-313384937437 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G002082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082P00AtanValue.hi))) = q11EdgeS002G002082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G002082P00.l.lo = N3.frac (1684342336103) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1684342336103 : Int) * 2199023255552 = (1684342336103 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P00LogValue.lo) = q11EdgeS002G002082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G002082P00.l.hi = N3.frac (1684342336105) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1684342336105 : Int) * 2199023255552 = (1684342336105 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P00LogValue.hi) = q11EdgeS002G002082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G002082P00.a.lo = N3.frac (1653182587035) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1653182587035 : Int) * 1099511627776 = (1653182587035 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G002082P00AtanValue.lo = q11EdgeS002G002082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G002082P00.a.hi = N3.frac (1653182587037) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1653182587037 : Int) * 1099511627776 = (1653182587037 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G002082P00AtanValue.hi = q11EdgeS002G002082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G002082P00_exact : edge (q11EdgeS002G002082X - pinnedEdge 0) q11EdgeS002G002082Y = q11EdgeS002G002082P00 := by
  rw [q11EdgeS002G002082P00U_exact]
  exact q11EdgeS002G002082P00AtU_exact

end Li2Lean.P0.Q11Data
end
