/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G009.Coordinates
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
def q11EdgeS002G009082F02U : Rat := ((1536721144286170229861 : Rat) / 313977208394829445000)
def q11EdgeS002G009082F02LogArgument : Rat := ((2363932696715985513517277412426697576079321 : Rat) / 98581687391410157710469410639008025000000)
def q11EdgeS002G009082F02AtanArgument : Rat := ((1536721144286170229861 : Rat) / 49201843662500000000)
theorem q11EdgeS002G009082F02U_exact : q11EdgeS002G009082X + frequencyEdge 2 = q11EdgeS002G009082F02U := by
  have hBridge1 : q11EdgeS002G009082X = N3.frac (751778123299096617361) (313977208394829445000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751778123299096617361 : Int) * 2 + (5 : Int) * 313977208394829445000) * (313977208394829445000 : Int) = (1536721144286170229861 : Int) * 313977208394829445000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G009082X + frequencyEdge 2) = N3.frac (1536721144286170229861) (313977208394829445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G009082F02U = N3.frac (1536721144286170229861) (313977208394829445000) := rfl
  have hInt9 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1536721144286170229861 : Int) * 313977208394829445000 = (1536721144286170229861 : Int) * 313977208394829445000 := rfl
  have hBridge12 : (q11EdgeS002G009082X + frequencyEdge 2) = q11EdgeS002G009082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G009082F02LogArgument_exact : q11EdgeS002G009082F02U ^ 2 + q11EdgeS002G009082Y ^ 2 = q11EdgeS002G009082F02LogArgument := by
  have hBridge1 : q11EdgeS002G009082F02U = N3.frac (1536721144286170229861) (313977208394829445000) := rfl
  have hInt2 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1536721144286170229861 : Int) * (1536721144286170229861 : Int) * (98581687391410157710469410639008025000000 : Int) = (2361511875296196422103371162426697576079321 : Int) * 313977208394829445000 * 313977208394829445000 := rfl
  have hBridge6 : (q11EdgeS002G009082F02U * q11EdgeS002G009082F02U) = N3.frac (2361511875296196422103371162426697576079321) (98581687391410157710469410639008025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F02U ^ 2) = (q11EdgeS002G009082F02U * q11EdgeS002G009082F02U) := pow_two q11EdgeS002G009082F02U
  have hBridge8 : (q11EdgeS002G009082F02U ^ 2) = N3.frac (2361511875296196422103371162426697576079321) (98581687391410157710469410639008025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082Y = N3.frac (9840368732500000) (62795441678965889) := rfl
  have hInt10 : (62795441678965889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62795441678965889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3943267495656406308418776425560321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9840368732500000 : Int) * (9840368732500000 : Int) * (3943267495656406308418776425560321 : Int) = (96832856791563656556250000000000 : Int) * 62795441678965889 * 62795441678965889 := rfl
  have hBridge14 : (q11EdgeS002G009082Y * q11EdgeS002G009082Y) = N3.frac (96832856791563656556250000000000) (3943267495656406308418776425560321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G009082Y ^ 2) = (q11EdgeS002G009082Y * q11EdgeS002G009082Y) := pow_two q11EdgeS002G009082Y
  have hBridge16 : (q11EdgeS002G009082Y ^ 2) = N3.frac (96832856791563656556250000000000) (3943267495656406308418776425560321) := hBridge15.trans hBridge14
  have hInt17 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3943267495656406308418776425560321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((2361511875296196422103371162426697576079321 : Int) * 3943267495656406308418776425560321 + (96832856791563656556250000000000 : Int) * 98581687391410157710469410639008025000000) * (98581687391410157710469410639008025000000 : Int) = (2363932696715985513517277412426697576079321 : Int) * 98581687391410157710469410639008025000000 * 3943267495656406308418776425560321 := rfl
  have hBridge21 : ((q11EdgeS002G009082F02U ^ 2) + (q11EdgeS002G009082Y ^ 2)) = N3.frac (2363932696715985513517277412426697576079321) (98581687391410157710469410639008025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G009082F02LogArgument = N3.frac (2363932696715985513517277412426697576079321) (98581687391410157710469410639008025000000) := rfl
  have hInt23 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2363932696715985513517277412426697576079321 : Int) * 98581687391410157710469410639008025000000 = (2363932696715985513517277412426697576079321 : Int) * 98581687391410157710469410639008025000000 := rfl
  have hBridge26 : ((q11EdgeS002G009082F02U ^ 2) + (q11EdgeS002G009082Y ^ 2)) = q11EdgeS002G009082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G009082F02AtanArgument_exact : q11EdgeS002G009082F02U / q11EdgeS002G009082Y = q11EdgeS002G009082F02AtanArgument := by
  have hBridge1 : q11EdgeS002G009082F02U = N3.frac (1536721144286170229861) (313977208394829445000) := rfl
  have hBridge2 : q11EdgeS002G009082Y = N3.frac (9840368732500000) (62795441678965889) := rfl
  have hInt3 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62795441678965889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49201843662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (9840368732500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1536721144286170229861 : Int) * 62795441678965889 * (49201843662500000000 : Int) = (1536721144286170229861 : Int) * 313977208394829445000 * (9840368732500000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G009082F02U / q11EdgeS002G009082Y) = N3.frac (1536721144286170229861) (49201843662500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G009082F02AtanArgument = N3.frac (1536721144286170229861) (49201843662500000000) := rfl
  have hInt10 : (49201843662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (49201843662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1536721144286170229861 : Int) * 49201843662500000000 = (1536721144286170229861 : Int) * 49201843662500000000 := rfl
  have hBridge13 : (q11EdgeS002G009082F02U / q11EdgeS002G009082Y) = q11EdgeS002G009082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G009082F02LogK : Int := 5
def q11EdgeS002G009082F02LogDown : Rat := ((411963474799 : Rat) / 549755813888)
def q11EdgeS002G009082F02LogUp : Rat := ((823926949599 : Rat) / 1099511627776)
def q11EdgeS002G009082F02LogY : Rat := ((-137792339089 : Rat) / 961719288687)
theorem q11EdgeS002G009082F02LogK_exact : logRed q11EdgeS002G009082F02LogArgument = q11EdgeS002G009082F02LogK := by
  have hBridge1 : q11EdgeS002G009082F02LogArgument = N3.frac (2363932696715985513517277412426697576079321) (98581687391410157710469410639008025000000) := rfl
  have hInt2 : (98581687391410157710469410639008025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (7063016784429305626051334067533393575081 : Int) * 2363932696715985513517277412426697576079321 + (-169367118335824649365022555818354374647977 : Int) * 98581687391410157710469410639008025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G009082F02LogArgument.num = (2363932696715985513517277412426697576079321 : Int) ∧ q11EdgeS002G009082F02LogArgument.den = (98581687391410157710469410639008025000000 : Nat) := N3.canonical hInt2 (7063016784429305626051334067533393575081) (-169367118335824649365022555818354374647977) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 2363932696715985513517277412426697576079321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2363932696715985513517277412426697576079321 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2363932696715985513517277412426697576079321 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 98581687391410157710469410639008025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (98581687391410157710469410639008025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 98581687391410157710469410639008025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1577306998262562523367510570224128400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2363932696715985513517277412426697576079321 : Int) * 1 * (1577306998262562523367510570224128400000000 : Int) = (2363932696715985513517277412426697576079321 : Int) * 98581687391410157710469410639008025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G009082F02LogArgument / pow2z (4 : Int)) = N3.frac (2363932696715985513517277412426697576079321) (1577306998262562523367510570224128400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1577306998262562523367510570224128400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1577306998262562523367510570224128399999999 rfl
  have hInt41 : (4 : Int) * 1577306998262562523367510570224128400000000 < (2363932696715985513517277412426697576079321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 782570097097706447081789956383579128237962 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G009082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (140 : Int) - 136 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G009082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G009082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2363932696715985513517277412426697576079321 : Int) - (Nat.log2 98581687391410157710469410639008025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G009082F02LogArgument (4) he hBridge42
theorem q11EdgeS002G009082F02LogDown_exact : rdn (q11EdgeS002G009082F02LogArgument / pow2z q11EdgeS002G009082F02LogK) = q11EdgeS002G009082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G009082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G009082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G009082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082F02LogArgument = N3.frac (2363932696715985513517277412426697576079321) (98581687391410157710469410639008025000000) := rfl
  have hInt10 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3154613996525125046735021140448256800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2363932696715985513517277412426697576079321 : Int) * 1 * (3154613996525125046735021140448256800000000 : Int) = (2363932696715985513517277412426697576079321 : Int) * 98581687391410157710469410639008025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082F02LogArgument / pow2z q11EdgeS002G009082F02LogK) = N3.frac (2363932696715985513517277412426697576079321) (3154613996525125046735021140448256800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3154613996525125046735021140448256800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (823926949598 : Int) * 3154613996525125046735021140448256800000000 ≤ (2363932696715985513517277412426697576079321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3000510005523781189460182574487066402820096 rfl
  have hInt18 : (2363932696715985513517277412426697576079321 : Int) * 1099511627776 < ((823926949598 : Int)+1) * 3154613996525125046735021140448256800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 154103991001343857274838565961190397179903 rfl
  have hBridge19 : (rdn (q11EdgeS002G009082F02LogArgument / pow2z q11EdgeS002G009082F02LogK)) = N3.frac (823926949598) 1099511627776 := root129_rdn_cert (823926949598 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G009082F02LogDown = N3.frac (411963474799) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (823926949598 : Int) * 549755813888 = (411963474799 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G009082F02LogArgument / pow2z q11EdgeS002G009082F02LogK)) = q11EdgeS002G009082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G009082F02LogUp_exact : rup (q11EdgeS002G009082F02LogArgument / pow2z q11EdgeS002G009082F02LogK) = q11EdgeS002G009082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G009082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G009082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G009082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082F02LogArgument = N3.frac (2363932696715985513517277412426697576079321) (98581687391410157710469410639008025000000) := rfl
  have hInt10 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3154613996525125046735021140448256800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2363932696715985513517277412426697576079321 : Int) * 1 * (3154613996525125046735021140448256800000000 : Int) = (2363932696715985513517277412426697576079321 : Int) * 98581687391410157710469410639008025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082F02LogArgument / pow2z q11EdgeS002G009082F02LogK) = N3.frac (2363932696715985513517277412426697576079321) (3154613996525125046735021140448256800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3154613996525125046735021140448256800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((823926949599 : Int)-1) * 3154613996525125046735021140448256800000000 < (2363932696715985513517277412426697576079321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3000510005523781189460182574487066402820095 rfl
  have hInt18 : (2363932696715985513517277412426697576079321 : Int) * 1099511627776 ≤ (823926949599 : Int) * 3154613996525125046735021140448256800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 154103991001343857274838565961190397179904 rfl
  have hBridge19 : (rup (q11EdgeS002G009082F02LogArgument / pow2z q11EdgeS002G009082F02LogK)) = N3.frac (823926949599) 1099511627776 := root129_rup_cert (823926949599 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G009082F02LogUp = N3.frac (823926949599) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (823926949599 : Int) * 1099511627776 = (823926949599 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G009082F02LogArgument / pow2z q11EdgeS002G009082F02LogK)) = q11EdgeS002G009082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G009082F02LogY_exact : logCoordinate q11EdgeS002G009082F02LogDown = q11EdgeS002G009082F02LogY := by
  have hBridge1 : q11EdgeS002G009082F02LogDown = N3.frac (411963474799) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((411963474799 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-137792339089 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G009082F02LogDown - (1 : Rat)) = N3.frac (-137792339089) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((411963474799 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (961719288687 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G009082F02LogDown + (1 : Rat)) = N3.frac (961719288687) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (961719288687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (961719288687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-137792339089 : Int) * 549755813888 * (961719288687 : Int) = (-137792339089 : Int) * 549755813888 * (961719288687 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G009082F02LogDown - (1 : Rat)) / (q11EdgeS002G009082F02LogDown + (1 : Rat))) = N3.frac (-137792339089) (961719288687) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G009082F02LogDown = ((q11EdgeS002G009082F02LogDown - (1 : Rat)) / (q11EdgeS002G009082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G009082F02LogDown = N3.frac (-137792339089) (961719288687) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G009082F02LogY = N3.frac (-137792339089) (961719288687) := rfl
  have hInt23 : (961719288687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (961719288687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-137792339089 : Int) * 961719288687 = (-137792339089 : Int) * 961719288687 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G009082F02LogDown = q11EdgeS002G009082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G009082F02LogH0 : Rat := ((262387141063184305356016397327954489360251807548151170441962673322119415244368414413250021423996869238010248926613867819148 : Rat) / 260581749152741063284778499760642960188892324414274811482408360803409481668940995594764829328719660980311599379125065976865)
def q11EdgeS002G009082F02LogH1 : Rat := ((95087044106683045841193115444098626828631792390220060827547570451138725210485843626239719248762123 : Rat) / 281739242023596714932959036258317682233949147334002938026961000008794026350353683375244269297795585)
def q11EdgeS002G009082F02LogH2 : Rat := ((61830737141804773519469201248870186872976567346975571222912705287041206368 : Rat) / 304614581620233311388351846898043414046193235826764081283308726734070250465)
def q11EdgeS002G009082F02LogH3 : Rat := ((9562688039068222772429043045051137447805197073655 : Rat) / 65869449118414444274048721324861107477241629657997)
def q11EdgeS002G009082F02LogH4 : Rat := ((1149424938995942591574772 : Rat) / 10173943892558921708023659)
def q11EdgeS002G009082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G009082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G009082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G009082F02LogP1 : Rat := ((18986728711617957349921 : Rat) / 924903990232629246183969)
def q11EdgeS002G009082F02LogP2 : Rat := ((360495867168577698637218919849983385238706241 : Rat) / 855447391148239536026606770452741655548592592961)
def q11EdgeS002G009082F02LogP3 : Rat := ((6844637231589247538482557143120724130272735210107576689682963556961 : Rat) / 791206705507099510099615186748164711808294119030556055281321368140442209)
def q11EdgeS002G009082F02LogP4 : Rat := ((129957270245624816282596346438067542461206177273568000754036086878997860548592239492350081 : Rat) / 731790239022329129695997496774851122685582200867540098771327272750114354156762813961673426747521)
def q11EdgeS002G009082F02LogP5 : Rat := ((2467463434256098771770825876754185320683619976022341372584695638661709331778076921898028123349794805407149693601 : Rat) / 676835712085041722817606492884786909581538504972142367486774963125738913425820767778609946308362755793017141244480690849)
def q11EdgeS002G009082F02LogP6 : Rat := ((46849058832057718641692844393385960480778977264071489864752812599066794384997194263049371349432792880283355231417493784394821091555521 : Rat) / 626008050839398090243211420493219857641258786123514155437007222801422226573599146957686800297804430765635172662428653897461202741367838068799681)
theorem q11EdgeS002G009082F02LogH6_exact : hsum (q11EdgeS002G009082F02LogY ^ 2) 6 0 = q11EdgeS002G009082F02LogH6 := by
  have hBridge1 : q11EdgeS002G009082F02LogY = N3.frac (-137792339089) (961719288687) := rfl
  have hInt2 : (961719288687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (961719288687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (924903990232629246183969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-137792339089 : Int) * (-137792339089 : Int) * (924903990232629246183969 : Int) = (18986728711617957349921 : Int) * 961719288687 * 961719288687 := rfl
  have hBridge6 : (q11EdgeS002G009082F02LogY * q11EdgeS002G009082F02LogY) = N3.frac (18986728711617957349921) (924903990232629246183969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F02LogY ^ 2) = (q11EdgeS002G009082F02LogY * q11EdgeS002G009082F02LogY) := pow_two q11EdgeS002G009082F02LogY
  have hBridge8 : (q11EdgeS002G009082F02LogY ^ 2) = N3.frac (18986728711617957349921) (924903990232629246183969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G009082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G009082F02LogH5_exact : hsum (q11EdgeS002G009082F02LogY ^ 2) 5 1 = q11EdgeS002G009082F02LogH5 := by
  have hBridge1 : q11EdgeS002G009082F02LogY = N3.frac (-137792339089) (961719288687) := rfl
  have hInt2 : (961719288687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (961719288687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (924903990232629246183969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-137792339089 : Int) * (-137792339089 : Int) * (924903990232629246183969 : Int) = (18986728711617957349921 : Int) * 961719288687 * 961719288687 := rfl
  have hBridge6 : (q11EdgeS002G009082F02LogY * q11EdgeS002G009082F02LogY) = N3.frac (18986728711617957349921) (924903990232629246183969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F02LogY ^ 2) = (q11EdgeS002G009082F02LogY * q11EdgeS002G009082F02LogY) := pow_two q11EdgeS002G009082F02LogY
  have hBridge8 : (q11EdgeS002G009082F02LogY ^ 2) = N3.frac (18986728711617957349921) (924903990232629246183969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (924903990232629246183969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18986728711617957349921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 924903990232629246183969 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G009082F02LogY ^ 2) * q11EdgeS002G009082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G009082F02LogY ^ 2) * q11EdgeS002G009082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G009082F02LogY ^ 2) * q11EdgeS002G009082F02LogH6)) = q11EdgeS002G009082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082F02LogY ^ 2) 5 0 q11EdgeS002G009082F02LogH6 q11EdgeS002G009082F02LogH5 q11EdgeS002G009082F02LogH6_exact hBridge32
theorem q11EdgeS002G009082F02LogH4_exact : hsum (q11EdgeS002G009082F02LogY ^ 2) 4 2 = q11EdgeS002G009082F02LogH4 := by
  have hBridge1 : q11EdgeS002G009082F02LogY = N3.frac (-137792339089) (961719288687) := rfl
  have hInt2 : (961719288687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (961719288687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (924903990232629246183969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-137792339089 : Int) * (-137792339089 : Int) * (924903990232629246183969 : Int) = (18986728711617957349921 : Int) * 961719288687 * 961719288687 := rfl
  have hBridge6 : (q11EdgeS002G009082F02LogY * q11EdgeS002G009082F02LogY) = N3.frac (18986728711617957349921) (924903990232629246183969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F02LogY ^ 2) = (q11EdgeS002G009082F02LogY * q11EdgeS002G009082F02LogY) := pow_two q11EdgeS002G009082F02LogY
  have hBridge8 : (q11EdgeS002G009082F02LogY ^ 2) = N3.frac (18986728711617957349921) (924903990232629246183969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082F02LogH4 = N3.frac (1149424938995942591574772) (10173943892558921708023659) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (924903990232629246183969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10173943892558921708023659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18986728711617957349921 : Int) * (1 : Int) * (10173943892558921708023659 : Int) = (18986728711617957349921 : Int) * 924903990232629246183969 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G009082F02LogY ^ 2) * q11EdgeS002G009082F02LogH5) = N3.frac (18986728711617957349921) (10173943892558921708023659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10173943892558921708023659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10173943892558921708023659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10173943892558921708023659 + (18986728711617957349921 : Int) * 9) * (10173943892558921708023659 : Int) = (1149424938995942591574772 : Int) * 9 * 10173943892558921708023659 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G009082F02LogY ^ 2) * q11EdgeS002G009082F02LogH5)) = N3.frac (1149424938995942591574772) (10173943892558921708023659) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10173943892558921708023659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10173943892558921708023659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1149424938995942591574772 : Int) * 10173943892558921708023659 = (1149424938995942591574772 : Int) * 10173943892558921708023659 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G009082F02LogY ^ 2) * q11EdgeS002G009082F02LogH5)) = q11EdgeS002G009082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082F02LogY ^ 2) 4 1 q11EdgeS002G009082F02LogH5 q11EdgeS002G009082F02LogH4 q11EdgeS002G009082F02LogH5_exact hBridge32
theorem q11EdgeS002G009082F02LogH3_exact : hsum (q11EdgeS002G009082F02LogY ^ 2) 3 3 = q11EdgeS002G009082F02LogH3 := by
  have hBridge1 : q11EdgeS002G009082F02LogY = N3.frac (-137792339089) (961719288687) := rfl
  have hInt2 : (961719288687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (961719288687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (924903990232629246183969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-137792339089 : Int) * (-137792339089 : Int) * (924903990232629246183969 : Int) = (18986728711617957349921 : Int) * 961719288687 * 961719288687 := rfl
  have hBridge6 : (q11EdgeS002G009082F02LogY * q11EdgeS002G009082F02LogY) = N3.frac (18986728711617957349921) (924903990232629246183969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F02LogY ^ 2) = (q11EdgeS002G009082F02LogY * q11EdgeS002G009082F02LogY) := pow_two q11EdgeS002G009082F02LogY
  have hBridge8 : (q11EdgeS002G009082F02LogY ^ 2) = N3.frac (18986728711617957349921) (924903990232629246183969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082F02LogH3 = N3.frac (9562688039068222772429043045051137447805197073655) (65869449118414444274048721324861107477241629657997) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082F02LogH4 = N3.frac (1149424938995942591574772) (10173943892558921708023659) := rfl
  have hInt19 : (924903990232629246183969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10173943892558921708023659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9409921302630634896292674474980158211034518522571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18986728711617957349921 : Int) * (1149424938995942591574772 : Int) * (9409921302630634896292674474980158211034518522571 : Int) = (21823819491083982305195510010139890967239793012 : Int) * 924903990232629246183969 * 10173943892558921708023659 := rfl
  have hBridge23 : ((q11EdgeS002G009082F02LogY ^ 2) * q11EdgeS002G009082F02LogH4) = N3.frac (21823819491083982305195510010139890967239793012) (9409921302630634896292674474980158211034518522571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9409921302630634896292674474980158211034518522571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (65869449118414444274048721324861107477241629657997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9409921302630634896292674474980158211034518522571 + (21823819491083982305195510010139890967239793012 : Int) * 7) * (65869449118414444274048721324861107477241629657997 : Int) = (9562688039068222772429043045051137447805197073655 : Int) * 7 * 9409921302630634896292674474980158211034518522571 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G009082F02LogY ^ 2) * q11EdgeS002G009082F02LogH4)) = N3.frac (9562688039068222772429043045051137447805197073655) (65869449118414444274048721324861107477241629657997) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (65869449118414444274048721324861107477241629657997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (65869449118414444274048721324861107477241629657997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9562688039068222772429043045051137447805197073655 : Int) * 65869449118414444274048721324861107477241629657997 = (9562688039068222772429043045051137447805197073655 : Int) * 65869449118414444274048721324861107477241629657997 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G009082F02LogY ^ 2) * q11EdgeS002G009082F02LogH4)) = q11EdgeS002G009082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082F02LogY ^ 2) 3 2 q11EdgeS002G009082F02LogH4 q11EdgeS002G009082F02LogH3 q11EdgeS002G009082F02LogH4_exact hBridge32
theorem q11EdgeS002G009082F02LogH2_exact : hsum (q11EdgeS002G009082F02LogY ^ 2) 2 4 = q11EdgeS002G009082F02LogH2 := by
  have hBridge1 : q11EdgeS002G009082F02LogY = N3.frac (-137792339089) (961719288687) := rfl
  have hInt2 : (961719288687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (961719288687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (924903990232629246183969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-137792339089 : Int) * (-137792339089 : Int) * (924903990232629246183969 : Int) = (18986728711617957349921 : Int) * 961719288687 * 961719288687 := rfl
  have hBridge6 : (q11EdgeS002G009082F02LogY * q11EdgeS002G009082F02LogY) = N3.frac (18986728711617957349921) (924903990232629246183969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F02LogY ^ 2) = (q11EdgeS002G009082F02LogY * q11EdgeS002G009082F02LogY) := pow_two q11EdgeS002G009082F02LogY
  have hBridge8 : (q11EdgeS002G009082F02LogY ^ 2) = N3.frac (18986728711617957349921) (924903990232629246183969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082F02LogH2 = N3.frac (61830737141804773519469201248870186872976567346975571222912705287041206368) (304614581620233311388351846898043414046193235826764081283308726734070250465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082F02LogH3 = N3.frac (9562688039068222772429043045051137447805197073655) (65869449118414444274048721324861107477241629657997) := rfl
  have hInt19 : (924903990232629246183969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (65869449118414444274048721324861107477241629657997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (60922916324046662277670369379608682809238647165352816256661745346814050093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18986728711617957349921 : Int) * (9562688039068222772429043045051137447805197073655 : Int) * (60922916324046662277670369379608682809238647165352816256661745346814050093 : Int) = (181564163551622248359766373852300812747584036324550993250191988045431255 : Int) * 924903990232629246183969 * 65869449118414444274048721324861107477241629657997 := rfl
  have hBridge23 : ((q11EdgeS002G009082F02LogY ^ 2) * q11EdgeS002G009082F02LogH3) = N3.frac (181564163551622248359766373852300812747584036324550993250191988045431255) (60922916324046662277670369379608682809238647165352816256661745346814050093) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60922916324046662277670369379608682809238647165352816256661745346814050093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (304614581620233311388351846898043414046193235826764081283308726734070250465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 60922916324046662277670369379608682809238647165352816256661745346814050093 + (181564163551622248359766373852300812747584036324550993250191988045431255 : Int) * 5) * (304614581620233311388351846898043414046193235826764081283308726734070250465 : Int) = (61830737141804773519469201248870186872976567346975571222912705287041206368 : Int) * 5 * 60922916324046662277670369379608682809238647165352816256661745346814050093 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G009082F02LogY ^ 2) * q11EdgeS002G009082F02LogH3)) = N3.frac (61830737141804773519469201248870186872976567346975571222912705287041206368) (304614581620233311388351846898043414046193235826764081283308726734070250465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (304614581620233311388351846898043414046193235826764081283308726734070250465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (304614581620233311388351846898043414046193235826764081283308726734070250465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (61830737141804773519469201248870186872976567346975571222912705287041206368 : Int) * 304614581620233311388351846898043414046193235826764081283308726734070250465 = (61830737141804773519469201248870186872976567346975571222912705287041206368 : Int) * 304614581620233311388351846898043414046193235826764081283308726734070250465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G009082F02LogY ^ 2) * q11EdgeS002G009082F02LogH3)) = q11EdgeS002G009082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082F02LogY ^ 2) 2 3 q11EdgeS002G009082F02LogH3 q11EdgeS002G009082F02LogH2 q11EdgeS002G009082F02LogH3_exact hBridge32
theorem q11EdgeS002G009082F02LogH1_exact : hsum (q11EdgeS002G009082F02LogY ^ 2) 1 5 = q11EdgeS002G009082F02LogH1 := by
  have hBridge1 : q11EdgeS002G009082F02LogY = N3.frac (-137792339089) (961719288687) := rfl
  have hInt2 : (961719288687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (961719288687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (924903990232629246183969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-137792339089 : Int) * (-137792339089 : Int) * (924903990232629246183969 : Int) = (18986728711617957349921 : Int) * 961719288687 * 961719288687 := rfl
  have hBridge6 : (q11EdgeS002G009082F02LogY * q11EdgeS002G009082F02LogY) = N3.frac (18986728711617957349921) (924903990232629246183969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F02LogY ^ 2) = (q11EdgeS002G009082F02LogY * q11EdgeS002G009082F02LogY) := pow_two q11EdgeS002G009082F02LogY
  have hBridge8 : (q11EdgeS002G009082F02LogY ^ 2) = N3.frac (18986728711617957349921) (924903990232629246183969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082F02LogH1 = N3.frac (95087044106683045841193115444098626828631792390220060827547570451138725210485843626239719248762123) (281739242023596714932959036258317682233949147334002938026961000008794026350353683375244269297795585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082F02LogH2 = N3.frac (61830737141804773519469201248870186872976567346975571222912705287041206368) (304614581620233311388351846898043414046193235826764081283308726734070250465) := rfl
  have hInt19 : (924903990232629246183969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (304614581620233311388351846898043414046193235826764081283308726734070250465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (281739242023596714932959036258317682233949147334002938026961000008794026350353683375244269297795585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18986728711617957349921 : Int) * (61830737141804773519469201248870186872976567346975571222912705287041206368 : Int) * (281739242023596714932959036258317682233949147334002938026961000008794026350353683375244269297795585 : Int) = (1173963432150807530206770024659399417315409945552414818560570448207383093701282501158296149496928 : Int) * 924903990232629246183969 * 304614581620233311388351846898043414046193235826764081283308726734070250465 := rfl
  have hBridge23 : ((q11EdgeS002G009082F02LogY ^ 2) * q11EdgeS002G009082F02LogH2) = N3.frac (1173963432150807530206770024659399417315409945552414818560570448207383093701282501158296149496928) (281739242023596714932959036258317682233949147334002938026961000008794026350353683375244269297795585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (281739242023596714932959036258317682233949147334002938026961000008794026350353683375244269297795585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (281739242023596714932959036258317682233949147334002938026961000008794026350353683375244269297795585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 281739242023596714932959036258317682233949147334002938026961000008794026350353683375244269297795585 + (1173963432150807530206770024659399417315409945552414818560570448207383093701282501158296149496928 : Int) * 3) * (281739242023596714932959036258317682233949147334002938026961000008794026350353683375244269297795585 : Int) = (95087044106683045841193115444098626828631792390220060827547570451138725210485843626239719248762123 : Int) * 3 * 281739242023596714932959036258317682233949147334002938026961000008794026350353683375244269297795585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G009082F02LogY ^ 2) * q11EdgeS002G009082F02LogH2)) = N3.frac (95087044106683045841193115444098626828631792390220060827547570451138725210485843626239719248762123) (281739242023596714932959036258317682233949147334002938026961000008794026350353683375244269297795585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (281739242023596714932959036258317682233949147334002938026961000008794026350353683375244269297795585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (281739242023596714932959036258317682233949147334002938026961000008794026350353683375244269297795585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (95087044106683045841193115444098626828631792390220060827547570451138725210485843626239719248762123 : Int) * 281739242023596714932959036258317682233949147334002938026961000008794026350353683375244269297795585 = (95087044106683045841193115444098626828631792390220060827547570451138725210485843626239719248762123 : Int) * 281739242023596714932959036258317682233949147334002938026961000008794026350353683375244269297795585 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G009082F02LogY ^ 2) * q11EdgeS002G009082F02LogH2)) = q11EdgeS002G009082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082F02LogY ^ 2) 1 4 q11EdgeS002G009082F02LogH2 q11EdgeS002G009082F02LogH1 q11EdgeS002G009082F02LogH2_exact hBridge32
theorem q11EdgeS002G009082F02LogH0_exact : hsum (q11EdgeS002G009082F02LogY ^ 2) 0 6 = q11EdgeS002G009082F02LogH0 := by
  have hBridge1 : q11EdgeS002G009082F02LogY = N3.frac (-137792339089) (961719288687) := rfl
  have hInt2 : (961719288687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (961719288687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (924903990232629246183969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-137792339089 : Int) * (-137792339089 : Int) * (924903990232629246183969 : Int) = (18986728711617957349921 : Int) * 961719288687 * 961719288687 := rfl
  have hBridge6 : (q11EdgeS002G009082F02LogY * q11EdgeS002G009082F02LogY) = N3.frac (18986728711617957349921) (924903990232629246183969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F02LogY ^ 2) = (q11EdgeS002G009082F02LogY * q11EdgeS002G009082F02LogY) := pow_two q11EdgeS002G009082F02LogY
  have hBridge8 : (q11EdgeS002G009082F02LogY ^ 2) = N3.frac (18986728711617957349921) (924903990232629246183969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082F02LogH0 = N3.frac (262387141063184305356016397327954489360251807548151170441962673322119415244368414413250021423996869238010248926613867819148) (260581749152741063284778499760642960188892324414274811482408360803409481668940995594764829328719660980311599379125065976865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082F02LogH1 = N3.frac (95087044106683045841193115444098626828631792390220060827547570451138725210485843626239719248762123) (281739242023596714932959036258317682233949147334002938026961000008794026350353683375244269297795585) := rfl
  have hInt19 : (924903990232629246183969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (281739242023596714932959036258317682233949147334002938026961000008794026350353683375244269297795585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (260581749152741063284778499760642960188892324414274811482408360803409481668940995594764829328719660980311599379125065976865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18986728711617957349921 : Int) * (95087044106683045841193115444098626828631792390220060827547570451138725210485843626239719248762123 : Int) * (260581749152741063284778499760642960188892324414274811482408360803409481668940995594764829328719660980311599379125065976865 : Int) = (1805391910443242071237897567311529171359483133876358959554312518709933575427418818485192095277208257698649547488801842283 : Int) * 924903990232629246183969 * 281739242023596714932959036258317682233949147334002938026961000008794026350353683375244269297795585 := rfl
  have hBridge23 : ((q11EdgeS002G009082F02LogY ^ 2) * q11EdgeS002G009082F02LogH1) = N3.frac (1805391910443242071237897567311529171359483133876358959554312518709933575427418818485192095277208257698649547488801842283) (260581749152741063284778499760642960188892324414274811482408360803409481668940995594764829328719660980311599379125065976865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (260581749152741063284778499760642960188892324414274811482408360803409481668940995594764829328719660980311599379125065976865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (260581749152741063284778499760642960188892324414274811482408360803409481668940995594764829328719660980311599379125065976865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 260581749152741063284778499760642960188892324414274811482408360803409481668940995594764829328719660980311599379125065976865 + (1805391910443242071237897567311529171359483133876358959554312518709933575427418818485192095277208257698649547488801842283 : Int) * 1) * (260581749152741063284778499760642960188892324414274811482408360803409481668940995594764829328719660980311599379125065976865 : Int) = (262387141063184305356016397327954489360251807548151170441962673322119415244368414413250021423996869238010248926613867819148 : Int) * 1 * 260581749152741063284778499760642960188892324414274811482408360803409481668940995594764829328719660980311599379125065976865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G009082F02LogY ^ 2) * q11EdgeS002G009082F02LogH1)) = N3.frac (262387141063184305356016397327954489360251807548151170441962673322119415244368414413250021423996869238010248926613867819148) (260581749152741063284778499760642960188892324414274811482408360803409481668940995594764829328719660980311599379125065976865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (260581749152741063284778499760642960188892324414274811482408360803409481668940995594764829328719660980311599379125065976865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (260581749152741063284778499760642960188892324414274811482408360803409481668940995594764829328719660980311599379125065976865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (262387141063184305356016397327954489360251807548151170441962673322119415244368414413250021423996869238010248926613867819148 : Int) * 260581749152741063284778499760642960188892324414274811482408360803409481668940995594764829328719660980311599379125065976865 = (262387141063184305356016397327954489360251807548151170441962673322119415244368414413250021423996869238010248926613867819148 : Int) * 260581749152741063284778499760642960188892324414274811482408360803409481668940995594764829328719660980311599379125065976865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G009082F02LogY ^ 2) * q11EdgeS002G009082F02LogH1)) = q11EdgeS002G009082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082F02LogY ^ 2) 0 5 q11EdgeS002G009082F02LogH1 q11EdgeS002G009082F02LogH0 q11EdgeS002G009082F02LogH1_exact hBridge32
theorem q11EdgeS002G009082F02LogP0_exact : (q11EdgeS002G009082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G009082F02LogP0 := by
  have hBridge1 : q11EdgeS002G009082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G009082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G009082F02LogP1_exact : (q11EdgeS002G009082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G009082F02LogP1 := by
  have hBridge1 : q11EdgeS002G009082F02LogP1 = N3.frac (18986728711617957349921) (924903990232629246183969) := rfl
  have hBridge2 : q11EdgeS002G009082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G009082F02LogY = N3.frac (-137792339089) (961719288687) := rfl
  have hInt4 : (961719288687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (961719288687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (924903990232629246183969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-137792339089 : Int) * (-137792339089 : Int) * (924903990232629246183969 : Int) = (18986728711617957349921 : Int) * 961719288687 * 961719288687 := rfl
  have hBridge8 : (q11EdgeS002G009082F02LogY * q11EdgeS002G009082F02LogY) = N3.frac (18986728711617957349921) (924903990232629246183969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082F02LogY ^ 2) = (q11EdgeS002G009082F02LogY * q11EdgeS002G009082F02LogY) := pow_two q11EdgeS002G009082F02LogY
  have hBridge10 : (q11EdgeS002G009082F02LogY ^ 2) = N3.frac (18986728711617957349921) (924903990232629246183969) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (924903990232629246183969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (924903990232629246183969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (18986728711617957349921 : Int) * (924903990232629246183969 : Int) = (18986728711617957349921 : Int) * 1 * 924903990232629246183969 := rfl
  have hBridge15 : (q11EdgeS002G009082F02LogP0 * (q11EdgeS002G009082F02LogY ^ 2)) = N3.frac (18986728711617957349921) (924903990232629246183969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (924903990232629246183969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (924903990232629246183969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18986728711617957349921 : Int) * 924903990232629246183969 = (18986728711617957349921 : Int) * 924903990232629246183969 := rfl
  have hBridge19 : (q11EdgeS002G009082F02LogP0 * (q11EdgeS002G009082F02LogY ^ 2)) = q11EdgeS002G009082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082F02LogY ^ 2) 0 q11EdgeS002G009082F02LogP0 q11EdgeS002G009082F02LogP1 q11EdgeS002G009082F02LogP0_exact hBridge19
theorem q11EdgeS002G009082F02LogP2_exact : (q11EdgeS002G009082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G009082F02LogP2 := by
  have hBridge1 : q11EdgeS002G009082F02LogP2 = N3.frac (360495867168577698637218919849983385238706241) (855447391148239536026606770452741655548592592961) := rfl
  have hBridge2 : q11EdgeS002G009082F02LogP1 = N3.frac (18986728711617957349921) (924903990232629246183969) := rfl
  have hBridge3 : q11EdgeS002G009082F02LogY = N3.frac (-137792339089) (961719288687) := rfl
  have hInt4 : (961719288687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (961719288687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (924903990232629246183969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-137792339089 : Int) * (-137792339089 : Int) * (924903990232629246183969 : Int) = (18986728711617957349921 : Int) * 961719288687 * 961719288687 := rfl
  have hBridge8 : (q11EdgeS002G009082F02LogY * q11EdgeS002G009082F02LogY) = N3.frac (18986728711617957349921) (924903990232629246183969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082F02LogY ^ 2) = (q11EdgeS002G009082F02LogY * q11EdgeS002G009082F02LogY) := pow_two q11EdgeS002G009082F02LogY
  have hBridge10 : (q11EdgeS002G009082F02LogY ^ 2) = N3.frac (18986728711617957349921) (924903990232629246183969) := hBridge9.trans hBridge8
  have hInt11 : (924903990232629246183969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (924903990232629246183969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (855447391148239536026606770452741655548592592961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18986728711617957349921 : Int) * (18986728711617957349921 : Int) * (855447391148239536026606770452741655548592592961 : Int) = (360495867168577698637218919849983385238706241 : Int) * 924903990232629246183969 * 924903990232629246183969 := rfl
  have hBridge15 : (q11EdgeS002G009082F02LogP1 * (q11EdgeS002G009082F02LogY ^ 2)) = N3.frac (360495867168577698637218919849983385238706241) (855447391148239536026606770452741655548592592961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (855447391148239536026606770452741655548592592961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (855447391148239536026606770452741655548592592961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (360495867168577698637218919849983385238706241 : Int) * 855447391148239536026606770452741655548592592961 = (360495867168577698637218919849983385238706241 : Int) * 855447391148239536026606770452741655548592592961 := rfl
  have hBridge19 : (q11EdgeS002G009082F02LogP1 * (q11EdgeS002G009082F02LogY ^ 2)) = q11EdgeS002G009082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082F02LogY ^ 2) 1 q11EdgeS002G009082F02LogP1 q11EdgeS002G009082F02LogP2 q11EdgeS002G009082F02LogP1_exact hBridge19
theorem q11EdgeS002G009082F02LogP3_exact : (q11EdgeS002G009082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G009082F02LogP3 := by
  have hBridge1 : q11EdgeS002G009082F02LogP3 = N3.frac (6844637231589247538482557143120724130272735210107576689682963556961) (791206705507099510099615186748164711808294119030556055281321368140442209) := rfl
  have hBridge2 : q11EdgeS002G009082F02LogP2 = N3.frac (360495867168577698637218919849983385238706241) (855447391148239536026606770452741655548592592961) := rfl
  have hBridge3 : q11EdgeS002G009082F02LogY = N3.frac (-137792339089) (961719288687) := rfl
  have hInt4 : (961719288687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (961719288687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (924903990232629246183969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-137792339089 : Int) * (-137792339089 : Int) * (924903990232629246183969 : Int) = (18986728711617957349921 : Int) * 961719288687 * 961719288687 := rfl
  have hBridge8 : (q11EdgeS002G009082F02LogY * q11EdgeS002G009082F02LogY) = N3.frac (18986728711617957349921) (924903990232629246183969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082F02LogY ^ 2) = (q11EdgeS002G009082F02LogY * q11EdgeS002G009082F02LogY) := pow_two q11EdgeS002G009082F02LogY
  have hBridge10 : (q11EdgeS002G009082F02LogY ^ 2) = N3.frac (18986728711617957349921) (924903990232629246183969) := hBridge9.trans hBridge8
  have hInt11 : (855447391148239536026606770452741655548592592961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (924903990232629246183969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (791206705507099510099615186748164711808294119030556055281321368140442209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (360495867168577698637218919849983385238706241 : Int) * (18986728711617957349921 : Int) * (791206705507099510099615186748164711808294119030556055281321368140442209 : Int) = (6844637231589247538482557143120724130272735210107576689682963556961 : Int) * 855447391148239536026606770452741655548592592961 * 924903990232629246183969 := rfl
  have hBridge15 : (q11EdgeS002G009082F02LogP2 * (q11EdgeS002G009082F02LogY ^ 2)) = N3.frac (6844637231589247538482557143120724130272735210107576689682963556961) (791206705507099510099615186748164711808294119030556055281321368140442209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (791206705507099510099615186748164711808294119030556055281321368140442209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (791206705507099510099615186748164711808294119030556055281321368140442209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6844637231589247538482557143120724130272735210107576689682963556961 : Int) * 791206705507099510099615186748164711808294119030556055281321368140442209 = (6844637231589247538482557143120724130272735210107576689682963556961 : Int) * 791206705507099510099615186748164711808294119030556055281321368140442209 := rfl
  have hBridge19 : (q11EdgeS002G009082F02LogP2 * (q11EdgeS002G009082F02LogY ^ 2)) = q11EdgeS002G009082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082F02LogY ^ 2) 2 q11EdgeS002G009082F02LogP2 q11EdgeS002G009082F02LogP3 q11EdgeS002G009082F02LogP2_exact hBridge19
theorem q11EdgeS002G009082F02LogP4_exact : (q11EdgeS002G009082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G009082F02LogP4 := by
  have hBridge1 : q11EdgeS002G009082F02LogP4 = N3.frac (129957270245624816282596346438067542461206177273568000754036086878997860548592239492350081) (731790239022329129695997496774851122685582200867540098771327272750114354156762813961673426747521) := rfl
  have hBridge2 : q11EdgeS002G009082F02LogP3 = N3.frac (6844637231589247538482557143120724130272735210107576689682963556961) (791206705507099510099615186748164711808294119030556055281321368140442209) := rfl
  have hBridge3 : q11EdgeS002G009082F02LogY = N3.frac (-137792339089) (961719288687) := rfl
  have hInt4 : (961719288687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (961719288687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (924903990232629246183969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-137792339089 : Int) * (-137792339089 : Int) * (924903990232629246183969 : Int) = (18986728711617957349921 : Int) * 961719288687 * 961719288687 := rfl
  have hBridge8 : (q11EdgeS002G009082F02LogY * q11EdgeS002G009082F02LogY) = N3.frac (18986728711617957349921) (924903990232629246183969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082F02LogY ^ 2) = (q11EdgeS002G009082F02LogY * q11EdgeS002G009082F02LogY) := pow_two q11EdgeS002G009082F02LogY
  have hBridge10 : (q11EdgeS002G009082F02LogY ^ 2) = N3.frac (18986728711617957349921) (924903990232629246183969) := hBridge9.trans hBridge8
  have hInt11 : (791206705507099510099615186748164711808294119030556055281321368140442209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (924903990232629246183969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (731790239022329129695997496774851122685582200867540098771327272750114354156762813961673426747521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6844637231589247538482557143120724130272735210107576689682963556961 : Int) * (18986728711617957349921 : Int) * (731790239022329129695997496774851122685582200867540098771327272750114354156762813961673426747521 : Int) = (129957270245624816282596346438067542461206177273568000754036086878997860548592239492350081 : Int) * 791206705507099510099615186748164711808294119030556055281321368140442209 * 924903990232629246183969 := rfl
  have hBridge15 : (q11EdgeS002G009082F02LogP3 * (q11EdgeS002G009082F02LogY ^ 2)) = N3.frac (129957270245624816282596346438067542461206177273568000754036086878997860548592239492350081) (731790239022329129695997496774851122685582200867540098771327272750114354156762813961673426747521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (731790239022329129695997496774851122685582200867540098771327272750114354156762813961673426747521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (731790239022329129695997496774851122685582200867540098771327272750114354156762813961673426747521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (129957270245624816282596346438067542461206177273568000754036086878997860548592239492350081 : Int) * 731790239022329129695997496774851122685582200867540098771327272750114354156762813961673426747521 = (129957270245624816282596346438067542461206177273568000754036086878997860548592239492350081 : Int) * 731790239022329129695997496774851122685582200867540098771327272750114354156762813961673426747521 := rfl
  have hBridge19 : (q11EdgeS002G009082F02LogP3 * (q11EdgeS002G009082F02LogY ^ 2)) = q11EdgeS002G009082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082F02LogY ^ 2) 3 q11EdgeS002G009082F02LogP3 q11EdgeS002G009082F02LogP4 q11EdgeS002G009082F02LogP3_exact hBridge19
theorem q11EdgeS002G009082F02LogP5_exact : (q11EdgeS002G009082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G009082F02LogP5 := by
  have hBridge1 : q11EdgeS002G009082F02LogP5 = N3.frac (2467463434256098771770825876754185320683619976022341372584695638661709331778076921898028123349794805407149693601) (676835712085041722817606492884786909581538504972142367486774963125738913425820767778609946308362755793017141244480690849) := rfl
  have hBridge2 : q11EdgeS002G009082F02LogP4 = N3.frac (129957270245624816282596346438067542461206177273568000754036086878997860548592239492350081) (731790239022329129695997496774851122685582200867540098771327272750114354156762813961673426747521) := rfl
  have hBridge3 : q11EdgeS002G009082F02LogY = N3.frac (-137792339089) (961719288687) := rfl
  have hInt4 : (961719288687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (961719288687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (924903990232629246183969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-137792339089 : Int) * (-137792339089 : Int) * (924903990232629246183969 : Int) = (18986728711617957349921 : Int) * 961719288687 * 961719288687 := rfl
  have hBridge8 : (q11EdgeS002G009082F02LogY * q11EdgeS002G009082F02LogY) = N3.frac (18986728711617957349921) (924903990232629246183969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082F02LogY ^ 2) = (q11EdgeS002G009082F02LogY * q11EdgeS002G009082F02LogY) := pow_two q11EdgeS002G009082F02LogY
  have hBridge10 : (q11EdgeS002G009082F02LogY ^ 2) = N3.frac (18986728711617957349921) (924903990232629246183969) := hBridge9.trans hBridge8
  have hInt11 : (731790239022329129695997496774851122685582200867540098771327272750114354156762813961673426747521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (924903990232629246183969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (676835712085041722817606492884786909581538504972142367486774963125738913425820767778609946308362755793017141244480690849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (129957270245624816282596346438067542461206177273568000754036086878997860548592239492350081 : Int) * (18986728711617957349921 : Int) * (676835712085041722817606492884786909581538504972142367486774963125738913425820767778609946308362755793017141244480690849 : Int) = (2467463434256098771770825876754185320683619976022341372584695638661709331778076921898028123349794805407149693601 : Int) * 731790239022329129695997496774851122685582200867540098771327272750114354156762813961673426747521 * 924903990232629246183969 := rfl
  have hBridge15 : (q11EdgeS002G009082F02LogP4 * (q11EdgeS002G009082F02LogY ^ 2)) = N3.frac (2467463434256098771770825876754185320683619976022341372584695638661709331778076921898028123349794805407149693601) (676835712085041722817606492884786909581538504972142367486774963125738913425820767778609946308362755793017141244480690849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (676835712085041722817606492884786909581538504972142367486774963125738913425820767778609946308362755793017141244480690849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (676835712085041722817606492884786909581538504972142367486774963125738913425820767778609946308362755793017141244480690849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2467463434256098771770825876754185320683619976022341372584695638661709331778076921898028123349794805407149693601 : Int) * 676835712085041722817606492884786909581538504972142367486774963125738913425820767778609946308362755793017141244480690849 = (2467463434256098771770825876754185320683619976022341372584695638661709331778076921898028123349794805407149693601 : Int) * 676835712085041722817606492884786909581538504972142367486774963125738913425820767778609946308362755793017141244480690849 := rfl
  have hBridge19 : (q11EdgeS002G009082F02LogP4 * (q11EdgeS002G009082F02LogY ^ 2)) = q11EdgeS002G009082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082F02LogY ^ 2) 4 q11EdgeS002G009082F02LogP4 q11EdgeS002G009082F02LogP5 q11EdgeS002G009082F02LogP4_exact hBridge19
theorem q11EdgeS002G009082F02LogP6_exact : (q11EdgeS002G009082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G009082F02LogP6 := by
  have hBridge1 : q11EdgeS002G009082F02LogP6 = N3.frac (46849058832057718641692844393385960480778977264071489864752812599066794384997194263049371349432792880283355231417493784394821091555521) (626008050839398090243211420493219857641258786123514155437007222801422226573599146957686800297804430765635172662428653897461202741367838068799681) := rfl
  have hBridge2 : q11EdgeS002G009082F02LogP5 = N3.frac (2467463434256098771770825876754185320683619976022341372584695638661709331778076921898028123349794805407149693601) (676835712085041722817606492884786909581538504972142367486774963125738913425820767778609946308362755793017141244480690849) := rfl
  have hBridge3 : q11EdgeS002G009082F02LogY = N3.frac (-137792339089) (961719288687) := rfl
  have hInt4 : (961719288687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (961719288687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (924903990232629246183969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-137792339089 : Int) * (-137792339089 : Int) * (924903990232629246183969 : Int) = (18986728711617957349921 : Int) * 961719288687 * 961719288687 := rfl
  have hBridge8 : (q11EdgeS002G009082F02LogY * q11EdgeS002G009082F02LogY) = N3.frac (18986728711617957349921) (924903990232629246183969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082F02LogY ^ 2) = (q11EdgeS002G009082F02LogY * q11EdgeS002G009082F02LogY) := pow_two q11EdgeS002G009082F02LogY
  have hBridge10 : (q11EdgeS002G009082F02LogY ^ 2) = N3.frac (18986728711617957349921) (924903990232629246183969) := hBridge9.trans hBridge8
  have hInt11 : (676835712085041722817606492884786909581538504972142367486774963125738913425820767778609946308362755793017141244480690849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (924903990232629246183969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (626008050839398090243211420493219857641258786123514155437007222801422226573599146957686800297804430765635172662428653897461202741367838068799681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2467463434256098771770825876754185320683619976022341372584695638661709331778076921898028123349794805407149693601 : Int) * (18986728711617957349921 : Int) * (626008050839398090243211420493219857641258786123514155437007222801422226573599146957686800297804430765635172662428653897461202741367838068799681 : Int) = (46849058832057718641692844393385960480778977264071489864752812599066794384997194263049371349432792880283355231417493784394821091555521 : Int) * 676835712085041722817606492884786909581538504972142367486774963125738913425820767778609946308362755793017141244480690849 * 924903990232629246183969 := rfl
  have hBridge15 : (q11EdgeS002G009082F02LogP5 * (q11EdgeS002G009082F02LogY ^ 2)) = N3.frac (46849058832057718641692844393385960480778977264071489864752812599066794384997194263049371349432792880283355231417493784394821091555521) (626008050839398090243211420493219857641258786123514155437007222801422226573599146957686800297804430765635172662428653897461202741367838068799681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (626008050839398090243211420493219857641258786123514155437007222801422226573599146957686800297804430765635172662428653897461202741367838068799681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (626008050839398090243211420493219857641258786123514155437007222801422226573599146957686800297804430765635172662428653897461202741367838068799681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46849058832057718641692844393385960480778977264071489864752812599066794384997194263049371349432792880283355231417493784394821091555521 : Int) * 626008050839398090243211420493219857641258786123514155437007222801422226573599146957686800297804430765635172662428653897461202741367838068799681 = (46849058832057718641692844393385960480778977264071489864752812599066794384997194263049371349432792880283355231417493784394821091555521 : Int) * 626008050839398090243211420493219857641258786123514155437007222801422226573599146957686800297804430765635172662428653897461202741367838068799681 := rfl
  have hBridge19 : (q11EdgeS002G009082F02LogP5 * (q11EdgeS002G009082F02LogY ^ 2)) = q11EdgeS002G009082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082F02LogY ^ 2) 5 q11EdgeS002G009082F02LogP5 q11EdgeS002G009082F02LogP6 q11EdgeS002G009082F02LogP5_exact hBridge19
def q11EdgeS002G009082F02LogPositive : QI := ⟨((1746682187215 : Rat) / 549755813888), ((3493364374481 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G009082F02LogPositive_exact : logPos q11EdgeS002G009082F02LogArgument q11EdgeS002G009082F02LogK = q11EdgeS002G009082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G009082F02LogArgument q11EdgeS002G009082F02LogK q11EdgeS002G009082F02LogDown q11EdgeS002G009082F02LogUp q11EdgeS002G009082F02LogY q11EdgeS002G009082F02LogH0 q11EdgeS002G009082F02LogP6 q11EdgeS002G009082F02LogPositive
    q11EdgeS002G009082F02LogDown_exact q11EdgeS002G009082F02LogUp_exact q11EdgeS002G009082F02LogY_exact q11EdgeS002G009082F02LogH0_exact q11EdgeS002G009082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082F02LogDown = N3.frac (411963474799) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G009082F02LogUp = N3.frac (823926949599) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G009082F02LogY = N3.frac (-137792339089) (961719288687) := rfl
  have hBridge7 : q11EdgeS002G009082F02LogH0 = N3.frac (262387141063184305356016397327954489360251807548151170441962673322119415244368414413250021423996869238010248926613867819148) (260581749152741063284778499760642960188892324414274811482408360803409481668940995594764829328719660980311599379125065976865) := rfl
  have hBridge8 : q11EdgeS002G009082F02LogP6 = N3.frac (46849058832057718641692844393385960480778977264071489864752812599066794384997194263049371349432792880283355231417493784394821091555521) (626008050839398090243211420493219857641258786123514155437007222801422226573599146957686800297804430765635172662428653897461202741367838068799681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (411963474799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 411963474798 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G009082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (961719288687 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 961719288686 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-137792339089 : Int) * 1 < (0 : Int) * 961719288687 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137792339088 rfl
  have hBridge16 : q11EdgeS002G009082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G009082F02LogY) = N3.frac (137792339089) (961719288687) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-137792339089) (961719288687))
  have hInt18 : (961719288687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (260581749152741063284778499760642960188892324414274811482408360803409481668940995594764829328719660980311599379125065976865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (250606494439988400298533230504156547430635585394130415607802788765516618555045299903970832163061228058417060466507469287682552598226255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-137792339089 : Int) * (262387141063184305356016397327954489360251807548151170441962673322119415244368414413250021423996869238010248926613867819148 : Int) * (250606494439988400298533230504156547430635585394130415607802788765516618555045299903970832163061228058417060466507469287682552598226255 : Int) = (-36154937913971567777719130286857658536687659744100015772571154677082412589502408356471821926591891247718301267753276351105866143076172 : Int) * 961719288687 * 260581749152741063284778499760642960188892324414274811482408360803409481668940995594764829328719660980311599379125065976865 := rfl
  have hBridge22 : (q11EdgeS002G009082F02LogY * q11EdgeS002G009082F02LogH0) = N3.frac (-36154937913971567777719130286857658536687659744100015772571154677082412589502408356471821926591891247718301267753276351105866143076172) (250606494439988400298533230504156547430635585394130415607802788765516618555045299903970832163061228058417060466507469287682552598226255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (250606494439988400298533230504156547430635585394130415607802788765516618555045299903970832163061228058417060466507469287682552598226255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (250606494439988400298533230504156547430635585394130415607802788765516618555045299903970832163061228058417060466507469287682552598226255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-36154937913971567777719130286857658536687659744100015772571154677082412589502408356471821926591891247718301267753276351105866143076172 : Int) * (250606494439988400298533230504156547430635585394130415607802788765516618555045299903970832163061228058417060466507469287682552598226255 : Int) = (-72309875827943135555438260573715317073375319488200031545142309354164825179004816712943643853183782495436602535506552702211732286152344 : Int) * 1 * 250606494439988400298533230504156547430635585394130415607802788765516618555045299903970832163061228058417060466507469287682552598226255 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G009082F02LogY * q11EdgeS002G009082F02LogH0)) = N3.frac (-72309875827943135555438260573715317073375319488200031545142309354164825179004816712943643853183782495436602535506552702211732286152344) (250606494439988400298533230504156547430635585394130415607802788765516618555045299903970832163061228058417060466507469287682552598226255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (961719288687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (626008050839398090243211420493219857641258786123514155437007222801422226573599146957686800297804430765635172662428653897461202741367838068799681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (602044017365601264623927522147294256197054801413995099691654139948665111192313520865616529669333496923763597056659312996153298135607771656945028979212508847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (137792339089 : Int) * (46849058832057718641692844393385960480778977264071489864752812599066794384997194263049371349432792880283355231417493784394821091555521 : Int) * (602044017365601264623927522147294256197054801413995099691654139948665111192313520865616529669333496923763597056659312996153298135607771656945028979212508847 : Int) = (6455441400587407470695896907638350775419450302033560228181446302817083136857774606207704440129324904376309066450121369665881044503107464102060369 : Int) * 961719288687 * 626008050839398090243211420493219857641258786123514155437007222801422226573599146957686800297804430765635172662428653897461202741367838068799681 := rfl
  have hBridge32 : ((-q11EdgeS002G009082F02LogY) * q11EdgeS002G009082F02LogP6) = N3.frac (6455441400587407470695896907638350775419450302033560228181446302817083136857774606207704440129324904376309066450121369665881044503107464102060369) (602044017365601264623927522147294256197054801413995099691654139948665111192313520865616529669333496923763597056659312996153298135607771656945028979212508847) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (961719288687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (961719288687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (924903990232629246183969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-137792339089 : Int) * (-137792339089 : Int) * (924903990232629246183969 : Int) = (18986728711617957349921 : Int) * 961719288687 * 961719288687 := rfl
  have hBridge37 : (q11EdgeS002G009082F02LogY * q11EdgeS002G009082F02LogY) = N3.frac (18986728711617957349921) (924903990232629246183969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G009082F02LogY ^ 2) = (q11EdgeS002G009082F02LogY * q11EdgeS002G009082F02LogY) := pow_two q11EdgeS002G009082F02LogY
  have hBridge39 : (q11EdgeS002G009082F02LogY ^ 2) = N3.frac (18986728711617957349921) (924903990232629246183969) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (924903990232629246183969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (924903990232629246183969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 924903990232629246183969 - (18986728711617957349921 : Int) * 1) * (924903990232629246183969 : Int) = (905917261521011288834048 : Int) * 1 * 924903990232629246183969 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G009082F02LogY ^ 2)) = N3.frac (905917261521011288834048) (924903990232629246183969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (602044017365601264623927522147294256197054801413995099691654139948665111192313520865616529669333496923763597056659312996153298135607771656945028979212508847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (924903990232629246183969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (589685062759622943191116486013218121536468864871120853663555783971996636449191843124673440444061493433747928548063199656193685637504190640701870811459354624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (905917261521011288834048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (6455441400587407470695896907638350775419450302033560228181446302817083136857774606207704440129324904376309066450121369665881044503107464102060369 : Int) * 924903990232629246183969 * (589685062759622943191116486013218121536468864871120853663555783971996636449191843124673440444061493433747928548063199656193685637504190640701870811459354624 : Int) = (6455441400587407470695896907638350775419450302033560228181446302817083136857774606207704440129324904376309066450121369665881044503107464102060369 : Int) * 602044017365601264623927522147294256197054801413995099691654139948665111192313520865616529669333496923763597056659312996153298135607771656945028979212508847 * (905917261521011288834048 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G009082F02LogY) * q11EdgeS002G009082F02LogP6) / ((1 : Rat) - (q11EdgeS002G009082F02LogY ^ 2))) = N3.frac (6455441400587407470695896907638350775419450302033560228181446302817083136857774606207704440129324904376309066450121369665881044503107464102060369) (589685062759622943191116486013218121536468864871120853663555783971996636449191843124673440444061493433747928548063199656193685637504190640701870811459354624) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (589685062759622943191116486013218121536468864871120853663555783971996636449191843124673440444061493433747928548063199656193685637504190640701870811459354624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (294842531379811471595558243006609060768234432435560426831777891985998318224595921562336720222030746716873964274031599828096842818752095320350935405729677312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (6455441400587407470695896907638350775419450302033560228181446302817083136857774606207704440129324904376309066450121369665881044503107464102060369 : Int) * (294842531379811471595558243006609060768234432435560426831777891985998318224595921562336720222030746716873964274031599828096842818752095320350935405729677312 : Int) = (6455441400587407470695896907638350775419450302033560228181446302817083136857774606207704440129324904376309066450121369665881044503107464102060369 : Int) * 1 * 589685062759622943191116486013218121536468864871120853663555783971996636449191843124673440444061493433747928548063199656193685637504190640701870811459354624 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G009082F02LogY) * q11EdgeS002G009082F02LogP6) / ((1 : Rat) - (q11EdgeS002G009082F02LogY ^ 2)))) = N3.frac (6455441400587407470695896907638350775419450302033560228181446302817083136857774606207704440129324904376309066450121369665881044503107464102060369) (294842531379811471595558243006609060768234432435560426831777891985998318224595921562336720222030746716873964274031599828096842818752095320350935405729677312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS002G009082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G009082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G009082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G009082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((823926949599 : Int) * 549755813888 - (411963474799 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G009082F02LogUp - q11EdgeS002G009082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (823926949598 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (411963474799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (823926949598 : Int) = (1 : Int) * 1099511627776 * (411963474799 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G009082F02LogUp - q11EdgeS002G009082F02LogDown) / q11EdgeS002G009082F02LogDown) = N3.frac (1) (823926949598) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (250606494439988400298533230504156547430635585394130415607802788765516618555045299903970832163061228058417060466507469287682552598226255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (294842531379811471595558243006609060768234432435560426831777891985998318224595921562336720222030746716873964274031599828096842818752095320350935405729677312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (113514374581227416564289923557544488395770256487690764330234488414609352516469429801499637285481837485996476245502165933817284485219556698335110131205925765120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-72309875827943135555438260573715317073375319488200031545142309354164825179004816712943643853183782495436602535506552702211732286152344 : Int) * 294842531379811471595558243006609060768234432435560426831777891985998318224595921562336720222030746716873964274031599828096842818752095320350935405729677312 - (6455441400587407470695896907638350775419450302033560228181446302817083136857774606207704440129324904376309066450121369665881044503107464102060369 : Int) * 250606494439988400298533230504156547430635585394130415607802788765516618555045299903970832163061228058417060466507469287682552598226255) * (113514374581227416564289923557544488395770256487690764330234488414609352516469429801499637285481837485996476245502165933817284485219556698335110131205925765120 : Int) = (-32753382347972652052566636593511054562736721100768424809213948913254437835973874420404004879164487155971518915800507642414318418366256232385442474409224346321 : Int) * 250606494439988400298533230504156547430635585394130415607802788765516618555045299903970832163061228058417060466507469287682552598226255 * 294842531379811471595558243006609060768234432435560426831777891985998318224595921562336720222030746716873964274031599828096842818752095320350935405729677312 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G009082F02LogY * q11EdgeS002G009082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G009082F02LogY) * q11EdgeS002G009082F02LogP6) / ((1 : Rat) - (q11EdgeS002G009082F02LogY ^ 2))))) = N3.frac (-32753382347972652052566636593511054562736721100768424809213948913254437835973874420404004879164487155971518915800507642414318418366256232385442474409224346321) (113514374581227416564289923557544488395770256487690764330234488414609352516469429801499637285481837485996476245502165933817284485219556698335110131205925765120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G009082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (113514374581227416564289923557544488395770256487690764330234488414609352516469429801499637285481837485996476245502165933817284485219556698335110131205925765120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2165114871620701152120398017073526161113171701196494375805558937351405191735638233213417764386784314842156910810511892963739099220648893324567988037222400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-32753382347972652052566636593511054562736721100768424809213948913254437835973874420404004879164487155971518915800507642414318418366256232385442474409224346321 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 113514374581227416564289923557544488395770256487690764330234488414609352516469429801499637285481837485996476245502165933817284485219556698335110131205925765120) * (2165114871620701152120398017073526161113171701196494375805558937351405191735638233213417764386784314842156910810511892963739099220648893324567988037222400000000000000000000 : Int) = (6878995153847577659404005762611407400402837653320161368250779274500335055799965821938813670944592328441127840936347843961148686491912104114816858881168436554998772763638579 : Int) * 113514374581227416564289923557544488395770256487690764330234488414609352516469429801499637285481837485996476245502165933817284485219556698335110131205925765120 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G009082F02LogY * q11EdgeS002G009082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G009082F02LogY) * q11EdgeS002G009082F02LogP6) / ((1 : Rat) - (q11EdgeS002G009082F02LogY ^ 2))))) + ((q11EdgeS002G009082F02LogK : Rat) * L2.lo)) = N3.frac (6878995153847577659404005762611407400402837653320161368250779274500335055799965821938813670944592328441127840936347843961148686491912104114816858881168436554998772763638579) (2165114871620701152120398017073526161113171701196494375805558937351405191735638233213417764386784314842156910810511892963739099220648893324567988037222400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (250606494439988400298533230504156547430635585394130415607802788765516618555045299903970832163061228058417060466507469287682552598226255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (294842531379811471595558243006609060768234432435560426831777891985998318224595921562336720222030746716873964274031599828096842818752095320350935405729677312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (37838124860409138854763307852514829465256752162563588110078162804869784172156476600499879095160612495332158748500721977939094828406518899445036710401975255040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-72309875827943135555438260573715317073375319488200031545142309354164825179004816712943643853183782495436602535506552702211732286152344 : Int) * 294842531379811471595558243006609060768234432435560426831777891985998318224595921562336720222030746716873964274031599828096842818752095320350935405729677312 + (6455441400587407470695896907638350775419450302033560228181446302817083136857774606207704440129324904376309066450121369665881044503107464102060369 : Int) * 250606494439988400298533230504156547430635585394130415607802788765516618555045299903970832163061228058417060466507469287682552598226255) * (37838124860409138854763307852514829465256752162563588110078162804869784172156476600499879095160612495332158748500721977939094828406518899445036710401975255040 : Int) = (-10917794114333987391371444280358404647951730334565149358882702512518241394268240135007839477461518245690646246476916553749241654574509276039349909016879287397 : Int) * 250606494439988400298533230504156547430635585394130415607802788765516618555045299903970832163061228058417060466507469287682552598226255 * 294842531379811471595558243006609060768234432435560426831777891985998318224595921562336720222030746716873964274031599828096842818752095320350935405729677312 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G009082F02LogY * q11EdgeS002G009082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G009082F02LogY) * q11EdgeS002G009082F02LogP6) / ((1 : Rat) - (q11EdgeS002G009082F02LogY ^ 2))))) = N3.frac (-10917794114333987391371444280358404647951730334565149358882702512518241394268240135007839477461518245690646246476916553749241654574509276039349909016879287397) (37838124860409138854763307852514829465256752162563588110078162804869784172156476600499879095160612495332158748500721977939094828406518899445036710401975255040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (37838124860409138854763307852514829465256752162563588110078162804869784172156476600499879095160612495332158748500721977939094828406518899445036710401975255040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (823926949598 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (37838124860409138854763307852514829465256752162563588110078162804869784172156476600499879095160612495332158748500721977939094828406518899445036710401975255040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-10917794114333987391371444280358404647951730334565149358882702512518241394268240135007839477461518245690646246476916553749241654574509276039349909016879287397 : Int) * 823926949598 + (1 : Int) * 37838124860409138854763307852514829465256752162563588110078162804869784172156476600499879095160612495332158748500721977939094828406518899445036710401975255040) * (37838124860409138854763307852514829465256752162563588110078162804869784172156476600499879095160612495332158748500721977939094828406518899445036710401975255040 : Int) = (-10917794114288063265599286157098604888515588170798584978391540681888080287487845891200333287002379401331040788823305936054005213660148914267011494389314210917 : Int) * 37838124860409138854763307852514829465256752162563588110078162804869784172156476600499879095160612495332158748500721977939094828406518899445036710401975255040 * 823926949598 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G009082F02LogY * q11EdgeS002G009082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G009082F02LogY) * q11EdgeS002G009082F02LogP6) / ((1 : Rat) - (q11EdgeS002G009082F02LogY ^ 2))))) + ((q11EdgeS002G009082F02LogUp - q11EdgeS002G009082F02LogDown) / q11EdgeS002G009082F02LogDown)) = N3.frac (-10917794114288063265599286157098604888515588170798584978391540681888080287487845891200333287002379401331040788823305936054005213660148914267011494389314210917) (37838124860409138854763307852514829465256752162563588110078162804869784172156476600499879095160612495332158748500721977939094828406518899445036710401975255040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G009082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (37838124860409138854763307852514829465256752162563588110078162804869784172156476600499879095160612495332158748500721977939094828406518899445036710401975255040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (721704957206900384040132672357842053704390567065498125268519645783801730578546077737805921462261438280718970270170630987913033073549631108189329345740800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-10917794114288063265599286157098604888515588170798584978391540681888080287487845891200333287002379401331040788823305936054005213660148914267011494389314210917 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 37838124860409138854763307852514829465256752162563588110078162804869784172156476600499879095160612495332158748500721977939094828406518899445036710401975255040) * (721704957206900384040132672357842053704390567065498125268519645783801730578546077737805921462261438280718970270170630987913033073549631108189329345740800000000000000000000 : Int) = (2292998384648337948135993241131606631560336436999972462080412766627959043939506259118027534306586827407583224504099482619937625967410288769203214928794754177833526662993647 : Int) * 37838124860409138854763307852514829465256752162563588110078162804869784172156476600499879095160612495332158748500721977939094828406518899445036710401975255040 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G009082F02LogY * q11EdgeS002G009082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G009082F02LogY) * q11EdgeS002G009082F02LogP6) / ((1 : Rat) - (q11EdgeS002G009082F02LogY ^ 2))))) + ((q11EdgeS002G009082F02LogUp - q11EdgeS002G009082F02LogDown) / q11EdgeS002G009082F02LogDown)) + ((q11EdgeS002G009082F02LogK : Rat) * L2.hi)) = N3.frac (2292998384648337948135993241131606631560336436999972462080412766627959043939506259118027534306586827407583224504099482619937625967410288769203214928794754177833526662993647) (721704957206900384040132672357842053704390567065498125268519645783801730578546077737805921462261438280718970270170630987913033073549631108189329345740800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2165114871620701152120398017073526161113171701196494375805558937351405191735638233213417764386784314842156910810511892963739099220648893324567988037222400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3493364374430 : Int) * 2165114871620701152120398017073526161113171701196494375805558937351405191735638233213417764386784314842156910810511892963739099220648893324567988037222400000000000000000000 ≤ (6878995153847577659404005762611407400402837653320161368250779274500335055799965821938813670944592328441127840936347843961148686491912104114816858881168436554998772763638579 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1825221170816003107081614231862173948044139239405961389260567550994148218729194445362825971118852047771042686923086964812758886548219628905636898636450391030588100841570304 rfl
  have hInt115 : (6878995153847577659404005762611407400402837653320161368250779274500335055799965821938813670944592328441127840936347843961148686491912104114816858881168436554998772763638579 : Int) * 1099511627776 < ((3493364374430 : Int)+1) * 2165114871620701152120398017073526161113171701196494375805558937351405191735638233213417764386784314842156910810511892963739099220648893324567988037222400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 339893700804698045038783785211352213069032461790532986544991386357256973006443787850591793267932267071114223887424928150980212672429264418931089400772008969411899158429695 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G009082F02LogY * q11EdgeS002G009082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G009082F02LogY) * q11EdgeS002G009082F02LogP6) / ((1 : Rat) - (q11EdgeS002G009082F02LogY ^ 2))))) + ((q11EdgeS002G009082F02LogK : Rat) * L2.lo))) = N3.frac (3493364374430) 1099511627776 := root129_rdn_cert (3493364374430 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (721704957206900384040132672357842053704390567065498125268519645783801730578546077737805921462261438280718970270170630987913033073549631108189329345740800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3493364374481 : Int)-1) * 721704957206900384040132672357842053704390567065498125268519645783801730578546077737805921462261438280718970270170630987913033073549631108189329345740800000000000000000000 < (2292998384648337948135993241131606631560336436999972462080412766627959043939506259118027534306586827407583224504099482619937625967410288769203214928794754177833526662993647 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 233898655927945383583191047344890457667448280934262011957157135723127272215060075170029775842449158168929596529323055396074422382272709596986655664733478374842194116739071 rfl
  have hInt119 : (2292998384648337948135993241131606631560336436999972462080412766627959043939506259118027534306586827407583224504099482619937625967410288769203214928794754177833526662993647 : Int) * 1099511627776 ≤ (3493364374481 : Int) * 721704957206900384040132672357842053704390567065498125268519645783801730578546077737805921462261438280718970270170630987913033073549631108189329345740800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 487806301278955000456941625012951596036942286131236113311362510060674458363486002567776145619812280111789373740847575591838610691276921511202673681007321625157805883260928 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G009082F02LogY * q11EdgeS002G009082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G009082F02LogY) * q11EdgeS002G009082F02LogP6) / ((1 : Rat) - (q11EdgeS002G009082F02LogY ^ 2))))) + ((q11EdgeS002G009082F02LogUp - q11EdgeS002G009082F02LogDown) / q11EdgeS002G009082F02LogDown)) + ((q11EdgeS002G009082F02LogK : Rat) * L2.hi))) = N3.frac (3493364374481) 1099511627776 := root129_rup_cert (3493364374481 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G009082F02LogPositive.lo = N3.frac (1746682187215) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G009082F02LogPositive.hi = N3.frac (3493364374481) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3493364374430 : Int) * 549755813888 = (1746682187215 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G009082F02LogY * q11EdgeS002G009082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G009082F02LogY) * q11EdgeS002G009082F02LogP6) / ((1 : Rat) - (q11EdgeS002G009082F02LogY ^ 2))))) + ((q11EdgeS002G009082F02LogK : Rat) * L2.lo))) = q11EdgeS002G009082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3493364374481 : Int) * 1099511627776 = (3493364374481 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G009082F02LogY * q11EdgeS002G009082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G009082F02LogY) * q11EdgeS002G009082F02LogP6) / ((1 : Rat) - (q11EdgeS002G009082F02LogY ^ 2))))) + ((q11EdgeS002G009082F02LogUp - q11EdgeS002G009082F02LogDown) / q11EdgeS002G009082F02LogDown)) + ((q11EdgeS002G009082F02LogK : Rat) * L2.hi))) = q11EdgeS002G009082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G009082F02LogValue : QI := ⟨((1746682187215 : Rat) / 549755813888), ((3493364374481 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G009082F02LogValue_exact : logI q11EdgeS002G009082F02LogArgument = q11EdgeS002G009082F02LogValue := by
  refine q11LogI082_exact q11EdgeS002G009082F02LogArgument q11EdgeS002G009082F02LogK q11EdgeS002G009082F02LogPositive q11EdgeS002G009082F02LogValue q11EdgeS002G009082F02LogK_exact q11EdgeS002G009082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082F02LogArgument = N3.frac (2363932696715985513517277412426697576079321) (98581687391410157710469410639008025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98581687391410157710469410639008025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98581687391410157710469410639008024999999 rfl
  have hInt7 : (0 : Int) * 98581687391410157710469410639008025000000 < (2363932696715985513517277412426697576079321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2363932696715985513517277412426697576079320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G009082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G009082F02LogPositive.lo = N3.frac (1746682187215) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G009082F02LogPositive.hi = N3.frac (3493364374481) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G009082F02LogValue.lo = N3.frac (1746682187215) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G009082F02LogValue.hi = N3.frac (3493364374481) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1746682187215 : Int) * 549755813888 = (1746682187215 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G009082F02LogPositive.lo = q11EdgeS002G009082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3493364374481 : Int) * 1099511627776 = (3493364374481 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G009082F02LogPositive.hi = q11EdgeS002G009082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G009082F02AtanMagnitude : Rat := ((1536721144286170229861 : Rat) / 49201843662500000000)
def q11EdgeS002G009082F02AtanReduced : Rat := ((49201843662500000000 : Rat) / 1536721144286170229861)
def q11EdgeS002G009082F02AtanRatio : Rat := ((49201843662500000000 : Rat) / 1536721144286170229861)
def q11EdgeS002G009082F02AtanDown : Rat := ((17601761847 : Rat) / 549755813888)
def q11EdgeS002G009082F02AtanUp : Rat := ((35203523695 : Rat) / 1099511627776)
def q11EdgeS002G009082F02AtanIndex : Nat := 0
theorem q11EdgeS002G009082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G009082F02AtanArgument = q11EdgeS002G009082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G009082F02AtanArgument = N3.frac (1536721144286170229861) (49201843662500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (49201843662500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49201843662499999999 rfl
  have hInt5 : (0 : Int) * 49201843662500000000 ≤ (1536721144286170229861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1536721144286170229861 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G009082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G009082F02AtanMagnitude = N3.frac (1536721144286170229861) (49201843662500000000) := rfl
  have hInt8 : (49201843662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (49201843662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1536721144286170229861 : Int) * 49201843662500000000 = (1536721144286170229861 : Int) * 49201843662500000000 := rfl
  have hBridge11 : q11EdgeS002G009082F02AtanArgument = q11EdgeS002G009082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G009082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G009082F02AtanMagnitude = q11EdgeS002G009082F02AtanReduced := by
  have hBridge1 : q11EdgeS002G009082F02AtanMagnitude = N3.frac (1536721144286170229861) (49201843662500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (49201843662500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49201843662499999999 rfl
  have hInt5 : (1 : Int) * 49201843662500000000 < (1536721144286170229861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1487519300623670229860 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G009082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (49201843662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1536721144286170229861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1536721144286170229861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 49201843662500000000 * (1536721144286170229861 : Int) = (49201843662500000000 : Int) * 1 * (1536721144286170229861 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G009082F02AtanMagnitude) = N3.frac (49201843662500000000) (1536721144286170229861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G009082F02AtanReduced = N3.frac (49201843662500000000) (1536721144286170229861) := rfl
  have hInt14 : (1536721144286170229861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1536721144286170229861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (49201843662500000000 : Int) * 1536721144286170229861 = (49201843662500000000 : Int) * 1536721144286170229861 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G009082F02AtanMagnitude) = q11EdgeS002G009082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G009082F02AtanIndex_exact : atIdx q11EdgeS002G009082F02AtanReduced = q11EdgeS002G009082F02AtanIndex := by
  have hBridge1 : q11EdgeS002G009082F02AtanReduced = N3.frac (49201843662500000000) (1536721144286170229861) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1536721144286170229861 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1536721144286170229860 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (49201843662500000000 : Int) * 8 < (1 : Int) * 1536721144286170229861 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1143106394986170229860 rfl
  have hBridge13 : q11EdgeS002G009082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G009082F02AtanIndex]
theorem q11EdgeS002G009082F02AtanRatio_exact : (q11EdgeS002G009082F02AtanReduced - (q11EdgeS002G009082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G009082F02AtanReduced * ((q11EdgeS002G009082F02AtanIndex : Rat) / 4)) = q11EdgeS002G009082F02AtanRatio := by
  have hBridge1 : q11EdgeS002G009082F02AtanReduced = N3.frac (49201843662500000000) (1536721144286170229861) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G009082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G009082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G009082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G009082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1536721144286170229861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1536721144286170229861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((49201843662500000000 : Int) * 1 - (0 : Int) * 1536721144286170229861) * (1536721144286170229861 : Int) = (49201843662500000000 : Int) * 1536721144286170229861 * 1 := rfl
  have hBridge16 : (q11EdgeS002G009082F02AtanReduced - ((q11EdgeS002G009082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (49201843662500000000) (1536721144286170229861) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1536721144286170229861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49201843662500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1536721144286170229861 * 1 := rfl
  have hBridge22 : (q11EdgeS002G009082F02AtanReduced * ((q11EdgeS002G009082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G009082F02AtanReduced * ((q11EdgeS002G009082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1536721144286170229861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1536721144286170229861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (49201843662500000000 : Int) * 1 * (1536721144286170229861 : Int) = (49201843662500000000 : Int) * 1536721144286170229861 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G009082F02AtanReduced - ((q11EdgeS002G009082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G009082F02AtanReduced * ((q11EdgeS002G009082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (49201843662500000000) (1536721144286170229861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G009082F02AtanRatio = N3.frac (49201843662500000000) (1536721144286170229861) := rfl
  have hInt35 : (1536721144286170229861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1536721144286170229861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (49201843662500000000 : Int) * 1536721144286170229861 = (49201843662500000000 : Int) * 1536721144286170229861 := rfl
  have hBridge38 : ((q11EdgeS002G009082F02AtanReduced - ((q11EdgeS002G009082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G009082F02AtanReduced * ((q11EdgeS002G009082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G009082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G009082F02AtanDown_exact : rdn q11EdgeS002G009082F02AtanRatio = q11EdgeS002G009082F02AtanDown := by
  have hBridge1 : q11EdgeS002G009082F02AtanRatio = N3.frac (49201843662500000000) (1536721144286170229861) := rfl
  have hInt2 : 0 < (1536721144286170229861 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (35203523694 : Int) * 1536721144286170229861 ≤ (49201843662500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 986658166170860173466 rfl
  have hInt4 : (49201843662500000000 : Int) * 1099511627776 < ((35203523694 : Int)+1) * 1536721144286170229861 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 550062978115310056394 rfl
  have hBridge5 : (rdn q11EdgeS002G009082F02AtanRatio) = N3.frac (35203523694) 1099511627776 := root129_rdn_cert (35203523694 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G009082F02AtanDown = N3.frac (17601761847) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (35203523694 : Int) * 549755813888 = (17601761847 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G009082F02AtanRatio) = q11EdgeS002G009082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G009082F02AtanUp_exact : rup q11EdgeS002G009082F02AtanRatio = q11EdgeS002G009082F02AtanUp := by
  have hBridge1 : q11EdgeS002G009082F02AtanRatio = N3.frac (49201843662500000000) (1536721144286170229861) := rfl
  have hInt2 : 0 < (1536721144286170229861 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((35203523695 : Int)-1) * 1536721144286170229861 < (49201843662500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 986658166170860173465 rfl
  have hInt4 : (49201843662500000000 : Int) * 1099511627776 ≤ (35203523695 : Int) * 1536721144286170229861 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 550062978115310056395 rfl
  have hBridge5 : (rup q11EdgeS002G009082F02AtanRatio) = N3.frac (35203523695) 1099511627776 := root129_rup_cert (35203523695 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G009082F02AtanUp = N3.frac (35203523695) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (35203523695 : Int) * 1099511627776 = (35203523695 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G009082F02AtanRatio) = q11EdgeS002G009082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G009082F02AtanH0 : Rat := ((970533886982304922409189458028417935246230946427551980123339877874979041079011671840545466462066847151737632933882411693 : Rat) / (385 * 2 ^ 390))
def q11EdgeS002G009082F02AtanH1 : Rat := ((3210349897611196604137294372214574253266141412422448551940598555657736211280440390024746971969449 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS002G009082F02AtanH2 : Rat := ((2124182596274033541130728360289341197721726243924099917072694302477937293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS002G009082F02AtanH3 : Rat := ((1003981922824737735728472132079671503853615721575 : Rat) / (77 * 2 ^ 156))
def q11EdgeS002G009082F02AtanH4 : Rat := ((3321757605759163686779303 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G009082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G009082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G009082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G009082F02AtanP1 : Rat := ((309822020118504851409 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G009082F02AtanP2 : Rat := ((95989684150311224900715852167469169285281 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G009082F02AtanP3 : Rat := ((29739717853986650584443558892510789154524460177360891635810929 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G009082F02AtanP4 : Rat := ((9214019463276509982338756377845742521152992063245759608982136609926105084363248961 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G009082F02AtanP5 : Rat := ((2854706123523550148653574573009210735161973507071277362299950781115019968664324284352507447503778636049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G009082F02AtanP6 : Rat := ((884450818034732349611671464308702864764724799306044758370718931496814464835966576437781834967248813496547154211015435843041 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G009082F02AtanH6_exact : hsum (-q11EdgeS002G009082F02AtanDown ^ 2) 6 0 = q11EdgeS002G009082F02AtanH6 := by
  have hBridge1 : q11EdgeS002G009082F02AtanDown = N3.frac (17601761847) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17601761847 : Int) * (17601761847 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (309822020118504851409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G009082F02AtanDown * q11EdgeS002G009082F02AtanDown) = N3.frac (309822020118504851409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F02AtanDown ^ 2) = (q11EdgeS002G009082F02AtanDown * q11EdgeS002G009082F02AtanDown) := pow_two q11EdgeS002G009082F02AtanDown
  have hBridge8 : (q11EdgeS002G009082F02AtanDown ^ 2) = N3.frac (309822020118504851409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082F02AtanDown ^ 2)) = N3.frac (-309822020118504851409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (309822020118504851409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G009082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G009082F02AtanH5_exact : hsum (-q11EdgeS002G009082F02AtanDown ^ 2) 5 1 = q11EdgeS002G009082F02AtanH5 := by
  have hBridge1 : q11EdgeS002G009082F02AtanDown = N3.frac (17601761847) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17601761847 : Int) * (17601761847 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (309822020118504851409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G009082F02AtanDown * q11EdgeS002G009082F02AtanDown) = N3.frac (309822020118504851409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F02AtanDown ^ 2) = (q11EdgeS002G009082F02AtanDown * q11EdgeS002G009082F02AtanDown) := pow_two q11EdgeS002G009082F02AtanDown
  have hBridge8 : (q11EdgeS002G009082F02AtanDown ^ 2) = N3.frac (309822020118504851409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082F02AtanDown ^ 2)) = N3.frac (-309822020118504851409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (309822020118504851409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-309822020118504851409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G009082F02AtanDown ^ 2)) * q11EdgeS002G009082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G009082F02AtanDown ^ 2)) * q11EdgeS002G009082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G009082F02AtanDown ^ 2)) * q11EdgeS002G009082F02AtanH6)) = q11EdgeS002G009082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082F02AtanDown ^ 2) 5 0 q11EdgeS002G009082F02AtanH6 q11EdgeS002G009082F02AtanH5 q11EdgeS002G009082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_81f0beb1c711dc79 : q11EdgeS002G009082F02AtanH4 = N3.frac (3321757605759163686779303) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G009082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082F02AtanH4_exact : hsum (-q11EdgeS002G009082F02AtanDown ^ 2) 4 2 = q11EdgeS002G009082F02AtanH4 := by
  have hBridge1 : q11EdgeS002G009082F02AtanDown = N3.frac (17601761847) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17601761847 : Int) * (17601761847 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (309822020118504851409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G009082F02AtanDown * q11EdgeS002G009082F02AtanDown) = N3.frac (309822020118504851409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F02AtanDown ^ 2) = (q11EdgeS002G009082F02AtanDown * q11EdgeS002G009082F02AtanDown) := pow_two q11EdgeS002G009082F02AtanDown
  have hBridge8 : (q11EdgeS002G009082F02AtanDown ^ 2) = N3.frac (309822020118504851409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082F02AtanDown ^ 2)) = N3.frac (-309822020118504851409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (309822020118504851409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082F02AtanH4 = N3.frac (3321757605759163686779303) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_81f0beb1c711dc79
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-309822020118504851409 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-309822020118504851409 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G009082F02AtanDown ^ 2)) * q11EdgeS002G009082F02AtanH5) = N3.frac (-309822020118504851409) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-309822020118504851409 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3321757605759163686779303 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G009082F02AtanDown ^ 2)) * q11EdgeS002G009082F02AtanH5)) = N3.frac (3321757605759163686779303) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3321757605759163686779303 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3321757605759163686779303 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G009082F02AtanDown ^ 2)) * q11EdgeS002G009082F02AtanH5)) = q11EdgeS002G009082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082F02AtanDown ^ 2) 4 1 q11EdgeS002G009082F02AtanH5 q11EdgeS002G009082F02AtanH4 q11EdgeS002G009082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_72c328e75ce07fbb : q11EdgeS002G009082F02AtanH3 = N3.frac (1003981922824737735728472132079671503853615721575) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G009082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082F02AtanH3_exact : hsum (-q11EdgeS002G009082F02AtanDown ^ 2) 3 3 = q11EdgeS002G009082F02AtanH3 := by
  have hBridge1 : q11EdgeS002G009082F02AtanDown = N3.frac (17601761847) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17601761847 : Int) * (17601761847 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (309822020118504851409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G009082F02AtanDown * q11EdgeS002G009082F02AtanDown) = N3.frac (309822020118504851409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F02AtanDown ^ 2) = (q11EdgeS002G009082F02AtanDown * q11EdgeS002G009082F02AtanDown) := pow_two q11EdgeS002G009082F02AtanDown
  have hBridge8 : (q11EdgeS002G009082F02AtanDown ^ 2) = N3.frac (309822020118504851409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082F02AtanDown ^ 2)) = N3.frac (-309822020118504851409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (309822020118504851409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082F02AtanH3 = N3.frac (1003981922824737735728472132079671503853615721575) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_72c328e75ce07fbb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082F02AtanH4 = N3.frac (3321757605759163686779303) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_81f0beb1c711dc79
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-309822020118504851409 : Int) * (3321757605759163686779303 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-114350405751145790937312916110438879976843103 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G009082F02AtanDown ^ 2)) * q11EdgeS002G009082F02AtanH4) = N3.frac (-114350405751145790937312916110438879976843103) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-114350405751145790937312916110438879976843103 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1003981922824737735728472132079671503853615721575 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G009082F02AtanDown ^ 2)) * q11EdgeS002G009082F02AtanH4)) = N3.frac (1003981922824737735728472132079671503853615721575) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1003981922824737735728472132079671503853615721575 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1003981922824737735728472132079671503853615721575 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G009082F02AtanDown ^ 2)) * q11EdgeS002G009082F02AtanH4)) = q11EdgeS002G009082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082F02AtanDown ^ 2) 3 2 q11EdgeS002G009082F02AtanH4 q11EdgeS002G009082F02AtanH3 q11EdgeS002G009082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c9c7343989c4bebe : q11EdgeS002G009082F02AtanH2 = N3.frac (2124182596274033541130728360289341197721726243924099917072694302477937293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G009082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082F02AtanH2_exact : hsum (-q11EdgeS002G009082F02AtanDown ^ 2) 2 4 = q11EdgeS002G009082F02AtanH2 := by
  have hBridge1 : q11EdgeS002G009082F02AtanDown = N3.frac (17601761847) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17601761847 : Int) * (17601761847 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (309822020118504851409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G009082F02AtanDown * q11EdgeS002G009082F02AtanDown) = N3.frac (309822020118504851409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F02AtanDown ^ 2) = (q11EdgeS002G009082F02AtanDown * q11EdgeS002G009082F02AtanDown) := pow_two q11EdgeS002G009082F02AtanDown
  have hBridge8 : (q11EdgeS002G009082F02AtanDown ^ 2) = N3.frac (309822020118504851409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082F02AtanDown ^ 2)) = N3.frac (-309822020118504851409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (309822020118504851409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082F02AtanH2 = N3.frac (2124182596274033541130728360289341197721726243924099917072694302477937293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c9c7343989c4bebe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082F02AtanH3 = N3.frac (1003981922824737735728472132079671503853615721575) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_72c328e75ce07fbb
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-309822020118504851409 : Int) * (1003981922824737735728472132079671503853615721575 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-311055707492021079835289058396528326643063900875828383472631690449175 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G009082F02AtanDown ^ 2)) * q11EdgeS002G009082F02AtanH3) = N3.frac (-311055707492021079835289058396528326643063900875828383472631690449175) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-311055707492021079835289058396528326643063900875828383472631690449175 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2124182596274033541130728360289341197721726243924099917072694302477937293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G009082F02AtanDown ^ 2)) * q11EdgeS002G009082F02AtanH3)) = N3.frac (2124182596274033541130728360289341197721726243924099917072694302477937293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2124182596274033541130728360289341197721726243924099917072694302477937293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2124182596274033541130728360289341197721726243924099917072694302477937293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G009082F02AtanDown ^ 2)) * q11EdgeS002G009082F02AtanH3)) = q11EdgeS002G009082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082F02AtanDown ^ 2) 2 3 q11EdgeS002G009082F02AtanH3 q11EdgeS002G009082F02AtanH2 q11EdgeS002G009082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_904a08bf56de090d : q11EdgeS002G009082F02AtanH1 = N3.frac (3210349897611196604137294372214574253266141412422448551940598555657736211280440390024746971969449) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G009082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082F02AtanH1_exact : hsum (-q11EdgeS002G009082F02AtanDown ^ 2) 1 5 = q11EdgeS002G009082F02AtanH1 := by
  have hBridge1 : q11EdgeS002G009082F02AtanDown = N3.frac (17601761847) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17601761847 : Int) * (17601761847 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (309822020118504851409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G009082F02AtanDown * q11EdgeS002G009082F02AtanDown) = N3.frac (309822020118504851409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F02AtanDown ^ 2) = (q11EdgeS002G009082F02AtanDown * q11EdgeS002G009082F02AtanDown) := pow_two q11EdgeS002G009082F02AtanDown
  have hBridge8 : (q11EdgeS002G009082F02AtanDown ^ 2) = N3.frac (309822020118504851409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082F02AtanDown ^ 2)) = N3.frac (-309822020118504851409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (309822020118504851409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082F02AtanH1 = N3.frac (3210349897611196604137294372214574253266141412422448551940598555657736211280440390024746971969449) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_904a08bf56de090d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082F02AtanH2 = N3.frac (2124182596274033541130728360289341197721726243924099917072694302477937293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c9c7343989c4bebe
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-309822020118504851409 : Int) * (2124182596274033541130728360289341197721726243924099917072694302477937293 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-658118543078191488197913526492910528527395217662092620856495785382974398117020719407784695837 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G009082F02AtanDown ^ 2)) * q11EdgeS002G009082F02AtanH2) = N3.frac (-658118543078191488197913526492910528527395217662092620856495785382974398117020719407784695837) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-658118543078191488197913526492910528527395217662092620856495785382974398117020719407784695837 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3210349897611196604137294372214574253266141412422448551940598555657736211280440390024746971969449 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G009082F02AtanDown ^ 2)) * q11EdgeS002G009082F02AtanH2)) = N3.frac (3210349897611196604137294372214574253266141412422448551940598555657736211280440390024746971969449) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3210349897611196604137294372214574253266141412422448551940598555657736211280440390024746971969449 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3210349897611196604137294372214574253266141412422448551940598555657736211280440390024746971969449 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G009082F02AtanDown ^ 2)) * q11EdgeS002G009082F02AtanH2)) = q11EdgeS002G009082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082F02AtanDown ^ 2) 1 4 q11EdgeS002G009082F02AtanH2 q11EdgeS002G009082F02AtanH1 q11EdgeS002G009082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_16bba253f104bb0e : q11EdgeS002G009082F02AtanH0 = N3.frac (970533886982304922409189458028417935246230946427551980123339877874979041079011671840545466462066847151737632933882411693) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G009082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082F02AtanH0_exact : hsum (-q11EdgeS002G009082F02AtanDown ^ 2) 0 6 = q11EdgeS002G009082F02AtanH0 := by
  have hBridge1 : q11EdgeS002G009082F02AtanDown = N3.frac (17601761847) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17601761847 : Int) * (17601761847 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (309822020118504851409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G009082F02AtanDown * q11EdgeS002G009082F02AtanDown) = N3.frac (309822020118504851409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F02AtanDown ^ 2) = (q11EdgeS002G009082F02AtanDown * q11EdgeS002G009082F02AtanDown) := pow_two q11EdgeS002G009082F02AtanDown
  have hBridge8 : (q11EdgeS002G009082F02AtanDown ^ 2) = N3.frac (309822020118504851409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082F02AtanDown ^ 2)) = N3.frac (-309822020118504851409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (309822020118504851409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082F02AtanH0 = N3.frac (970533886982304922409189458028417935246230946427551980123339877874979041079011671840545466462066847151737632933882411693) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_16bba253f104bb0e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082F02AtanH1 = N3.frac (3210349897611196604137294372214574253266141412422448551940598555657736211280440390024746971969449) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_904a08bf56de090d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-309822020118504851409 : Int) * (3210349897611196604137294372214574253266141412422448551940598555657736211280440390024746971969449 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-331545696855045381366090039120708910933829196716625774906071605635543370679597624702054058297474237737680747277534547 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G009082F02AtanDown ^ 2)) * q11EdgeS002G009082F02AtanH1) = N3.frac (-331545696855045381366090039120708910933829196716625774906071605635543370679597624702054058297474237737680747277534547) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-331545696855045381366090039120708910933829196716625774906071605635543370679597624702054058297474237737680747277534547 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970533886982304922409189458028417935246230946427551980123339877874979041079011671840545466462066847151737632933882411693 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G009082F02AtanDown ^ 2)) * q11EdgeS002G009082F02AtanH1)) = N3.frac (970533886982304922409189458028417935246230946427551980123339877874979041079011671840545466462066847151737632933882411693) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970533886982304922409189458028417935246230946427551980123339877874979041079011671840545466462066847151737632933882411693 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970533886982304922409189458028417935246230946427551980123339877874979041079011671840545466462066847151737632933882411693 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G009082F02AtanDown ^ 2)) * q11EdgeS002G009082F02AtanH1)) = q11EdgeS002G009082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082F02AtanDown ^ 2) 0 5 q11EdgeS002G009082F02AtanH1 q11EdgeS002G009082F02AtanH0 q11EdgeS002G009082F02AtanH1_exact hBridge33
theorem q11EdgeS002G009082F02AtanP0_exact : (q11EdgeS002G009082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G009082F02AtanP0 := by
  have hBridge1 : q11EdgeS002G009082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G009082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_38b1dc77a62092b5 : q11EdgeS002G009082F02AtanP1 = N3.frac (309822020118504851409) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G009082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082F02AtanP1_exact : (q11EdgeS002G009082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G009082F02AtanP1 := by
  have hBridge1 : q11EdgeS002G009082F02AtanP1 = N3.frac (309822020118504851409) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_38b1dc77a62092b5
  have hBridge2 : q11EdgeS002G009082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G009082F02AtanDown = N3.frac (17601761847) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17601761847 : Int) * (17601761847 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (309822020118504851409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G009082F02AtanDown * q11EdgeS002G009082F02AtanDown) = N3.frac (309822020118504851409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082F02AtanDown ^ 2) = (q11EdgeS002G009082F02AtanDown * q11EdgeS002G009082F02AtanDown) := pow_two q11EdgeS002G009082F02AtanDown
  have hBridge10 : (q11EdgeS002G009082F02AtanDown ^ 2) = N3.frac (309822020118504851409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (309822020118504851409 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (309822020118504851409 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082F02AtanP0 * (q11EdgeS002G009082F02AtanDown ^ 2)) = N3.frac (309822020118504851409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (309822020118504851409 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (309822020118504851409 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082F02AtanP0 * (q11EdgeS002G009082F02AtanDown ^ 2)) = q11EdgeS002G009082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082F02AtanDown ^ 2) 0 q11EdgeS002G009082F02AtanP0 q11EdgeS002G009082F02AtanP1 q11EdgeS002G009082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0639978180ac6430 : q11EdgeS002G009082F02AtanP2 = N3.frac (95989684150311224900715852167469169285281) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G009082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082F02AtanP2_exact : (q11EdgeS002G009082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G009082F02AtanP2 := by
  have hBridge1 : q11EdgeS002G009082F02AtanP2 = N3.frac (95989684150311224900715852167469169285281) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0639978180ac6430
  have hBridge2 : q11EdgeS002G009082F02AtanP1 = N3.frac (309822020118504851409) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_38b1dc77a62092b5
  have hBridge3 : q11EdgeS002G009082F02AtanDown = N3.frac (17601761847) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17601761847 : Int) * (17601761847 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (309822020118504851409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G009082F02AtanDown * q11EdgeS002G009082F02AtanDown) = N3.frac (309822020118504851409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082F02AtanDown ^ 2) = (q11EdgeS002G009082F02AtanDown * q11EdgeS002G009082F02AtanDown) := pow_two q11EdgeS002G009082F02AtanDown
  have hBridge10 : (q11EdgeS002G009082F02AtanDown ^ 2) = N3.frac (309822020118504851409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (309822020118504851409 : Int) * (309822020118504851409 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (95989684150311224900715852167469169285281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082F02AtanP1 * (q11EdgeS002G009082F02AtanDown ^ 2)) = N3.frac (95989684150311224900715852167469169285281) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (95989684150311224900715852167469169285281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (95989684150311224900715852167469169285281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082F02AtanP1 * (q11EdgeS002G009082F02AtanDown ^ 2)) = q11EdgeS002G009082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082F02AtanDown ^ 2) 1 q11EdgeS002G009082F02AtanP1 q11EdgeS002G009082F02AtanP2 q11EdgeS002G009082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d0e4da865f76be62 : q11EdgeS002G009082F02AtanP3 = N3.frac (29739717853986650584443558892510789154524460177360891635810929) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G009082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082F02AtanP3_exact : (q11EdgeS002G009082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G009082F02AtanP3 := by
  have hBridge1 : q11EdgeS002G009082F02AtanP3 = N3.frac (29739717853986650584443558892510789154524460177360891635810929) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d0e4da865f76be62
  have hBridge2 : q11EdgeS002G009082F02AtanP2 = N3.frac (95989684150311224900715852167469169285281) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0639978180ac6430
  have hBridge3 : q11EdgeS002G009082F02AtanDown = N3.frac (17601761847) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17601761847 : Int) * (17601761847 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (309822020118504851409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G009082F02AtanDown * q11EdgeS002G009082F02AtanDown) = N3.frac (309822020118504851409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082F02AtanDown ^ 2) = (q11EdgeS002G009082F02AtanDown * q11EdgeS002G009082F02AtanDown) := pow_two q11EdgeS002G009082F02AtanDown
  have hBridge10 : (q11EdgeS002G009082F02AtanDown ^ 2) = N3.frac (309822020118504851409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (95989684150311224900715852167469169285281 : Int) * (309822020118504851409 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (29739717853986650584443558892510789154524460177360891635810929 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082F02AtanP2 * (q11EdgeS002G009082F02AtanDown ^ 2)) = N3.frac (29739717853986650584443558892510789154524460177360891635810929) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29739717853986650584443558892510789154524460177360891635810929 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (29739717853986650584443558892510789154524460177360891635810929 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082F02AtanP2 * (q11EdgeS002G009082F02AtanDown ^ 2)) = q11EdgeS002G009082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082F02AtanDown ^ 2) 2 q11EdgeS002G009082F02AtanP2 q11EdgeS002G009082F02AtanP3 q11EdgeS002G009082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4819a1aa7593831a : q11EdgeS002G009082F02AtanP4 = N3.frac (9214019463276509982338756377845742521152992063245759608982136609926105084363248961) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G009082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082F02AtanP4_exact : (q11EdgeS002G009082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G009082F02AtanP4 := by
  have hBridge1 : q11EdgeS002G009082F02AtanP4 = N3.frac (9214019463276509982338756377845742521152992063245759608982136609926105084363248961) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4819a1aa7593831a
  have hBridge2 : q11EdgeS002G009082F02AtanP3 = N3.frac (29739717853986650584443558892510789154524460177360891635810929) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d0e4da865f76be62
  have hBridge3 : q11EdgeS002G009082F02AtanDown = N3.frac (17601761847) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17601761847 : Int) * (17601761847 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (309822020118504851409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G009082F02AtanDown * q11EdgeS002G009082F02AtanDown) = N3.frac (309822020118504851409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082F02AtanDown ^ 2) = (q11EdgeS002G009082F02AtanDown * q11EdgeS002G009082F02AtanDown) := pow_two q11EdgeS002G009082F02AtanDown
  have hBridge10 : (q11EdgeS002G009082F02AtanDown ^ 2) = N3.frac (309822020118504851409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29739717853986650584443558892510789154524460177360891635810929 : Int) * (309822020118504851409 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (9214019463276509982338756377845742521152992063245759608982136609926105084363248961 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082F02AtanP3 * (q11EdgeS002G009082F02AtanDown ^ 2)) = N3.frac (9214019463276509982338756377845742521152992063245759608982136609926105084363248961) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9214019463276509982338756377845742521152992063245759608982136609926105084363248961 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (9214019463276509982338756377845742521152992063245759608982136609926105084363248961 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082F02AtanP3 * (q11EdgeS002G009082F02AtanDown ^ 2)) = q11EdgeS002G009082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082F02AtanDown ^ 2) 3 q11EdgeS002G009082F02AtanP3 q11EdgeS002G009082F02AtanP4 q11EdgeS002G009082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1697ed7a55cfb533 : q11EdgeS002G009082F02AtanP5 = N3.frac (2854706123523550148653574573009210735161973507071277362299950781115019968664324284352507447503778636049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G009082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082F02AtanP5_exact : (q11EdgeS002G009082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G009082F02AtanP5 := by
  have hBridge1 : q11EdgeS002G009082F02AtanP5 = N3.frac (2854706123523550148653574573009210735161973507071277362299950781115019968664324284352507447503778636049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1697ed7a55cfb533
  have hBridge2 : q11EdgeS002G009082F02AtanP4 = N3.frac (9214019463276509982338756377845742521152992063245759608982136609926105084363248961) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4819a1aa7593831a
  have hBridge3 : q11EdgeS002G009082F02AtanDown = N3.frac (17601761847) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17601761847 : Int) * (17601761847 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (309822020118504851409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G009082F02AtanDown * q11EdgeS002G009082F02AtanDown) = N3.frac (309822020118504851409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082F02AtanDown ^ 2) = (q11EdgeS002G009082F02AtanDown * q11EdgeS002G009082F02AtanDown) := pow_two q11EdgeS002G009082F02AtanDown
  have hBridge10 : (q11EdgeS002G009082F02AtanDown ^ 2) = N3.frac (309822020118504851409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9214019463276509982338756377845742521152992063245759608982136609926105084363248961 : Int) * (309822020118504851409 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (2854706123523550148653574573009210735161973507071277362299950781115019968664324284352507447503778636049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082F02AtanP4 * (q11EdgeS002G009082F02AtanDown ^ 2)) = N3.frac (2854706123523550148653574573009210735161973507071277362299950781115019968664324284352507447503778636049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2854706123523550148653574573009210735161973507071277362299950781115019968664324284352507447503778636049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (2854706123523550148653574573009210735161973507071277362299950781115019968664324284352507447503778636049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082F02AtanP4 * (q11EdgeS002G009082F02AtanDown ^ 2)) = q11EdgeS002G009082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082F02AtanDown ^ 2) 4 q11EdgeS002G009082F02AtanP4 q11EdgeS002G009082F02AtanP5 q11EdgeS002G009082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3750ef6e8418cf91 : q11EdgeS002G009082F02AtanP6 = N3.frac (884450818034732349611671464308702864764724799306044758370718931496814464835966576437781834967248813496547154211015435843041) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G009082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082F02AtanP6_exact : (q11EdgeS002G009082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G009082F02AtanP6 := by
  have hBridge1 : q11EdgeS002G009082F02AtanP6 = N3.frac (884450818034732349611671464308702864764724799306044758370718931496814464835966576437781834967248813496547154211015435843041) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3750ef6e8418cf91
  have hBridge2 : q11EdgeS002G009082F02AtanP5 = N3.frac (2854706123523550148653574573009210735161973507071277362299950781115019968664324284352507447503778636049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1697ed7a55cfb533
  have hBridge3 : q11EdgeS002G009082F02AtanDown = N3.frac (17601761847) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17601761847 : Int) * (17601761847 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (309822020118504851409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G009082F02AtanDown * q11EdgeS002G009082F02AtanDown) = N3.frac (309822020118504851409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082F02AtanDown ^ 2) = (q11EdgeS002G009082F02AtanDown * q11EdgeS002G009082F02AtanDown) := pow_two q11EdgeS002G009082F02AtanDown
  have hBridge10 : (q11EdgeS002G009082F02AtanDown ^ 2) = N3.frac (309822020118504851409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2854706123523550148653574573009210735161973507071277362299950781115019968664324284352507447503778636049 : Int) * (309822020118504851409 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (884450818034732349611671464308702864764724799306044758370718931496814464835966576437781834967248813496547154211015435843041 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082F02AtanP5 * (q11EdgeS002G009082F02AtanDown ^ 2)) = N3.frac (884450818034732349611671464308702864764724799306044758370718931496814464835966576437781834967248813496547154211015435843041) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (884450818034732349611671464308702864764724799306044758370718931496814464835966576437781834967248813496547154211015435843041 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (884450818034732349611671464308702864764724799306044758370718931496814464835966576437781834967248813496547154211015435843041 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082F02AtanP5 * (q11EdgeS002G009082F02AtanDown ^ 2)) = q11EdgeS002G009082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082F02AtanDown ^ 2) 5 q11EdgeS002G009082F02AtanP5 q11EdgeS002G009082F02AtanP6 q11EdgeS002G009082F02AtanP5_exact hBridge19
def q11EdgeS002G009082F02AtanSeries : QI := ⟨((67119677096559694826605434727517276581712879748667854868158187557324783826684463957533429558565122141162374554175139904786978802970222813807875987083647017 : Rat) / (5005 * 2 ^ 507)), ((67119677098466964308115605282018459976099326001513412688934917651312538246452620973214398692415785110265959257307900222899996364087255046874873729289791447 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS002G009082F02AtanShifted : QI := ⟨((67119677096559694826605434727517276581712879748667854868158187557324783826684463957533429558565122141162374554175139904786978802970222813807875987083647017 : Rat) / (5005 * 2 ^ 507)), ((67119677098466964308115605282018459976099326001513412688934917651312538246452620973214398692415785110265959257307900222899996364087255046874873729289791447 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS002G009082F02AtanPositive : QI := ⟨((61549039032285973001251982362809804037061860970008098347761254033574288925887943959935688495263234761366426052435728409743824913261565710066093793591433642664296250358469 : Rat) / (95462799072265625 * 2 ^ 507)), ((61549039032322351279831608357486663035025054777414022637944456355501796317883202976467947576350234969330477784744518550168529232027481249855746092678460706435132545287483 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS002G009082F02AtanValue : QI := ⟨((1691917324311 : Rat) / 1099511627776), ((1691917324313 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_7dcb30648658f93f : q11EdgeS002G009082F02AtanSeries.lo = N3.frac (67119677096559694826605434727517276581712879748667854868158187557324783826684463957533429558565122141162374554175139904786978802970222813807875987083647017) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G009082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4ce9166713451165 : q11EdgeS002G009082F02AtanSeries.hi = N3.frac (67119677098466964308115605282018459976099326001513412688934917651312538246452620973214398692415785110265959257307900222899996364087255046874873729289791447) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G009082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082F02AtanSeries_exact : atser q11EdgeS002G009082F02AtanRatio = q11EdgeS002G009082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G009082F02AtanRatio q11EdgeS002G009082F02AtanDown q11EdgeS002G009082F02AtanUp q11EdgeS002G009082F02AtanH0 q11EdgeS002G009082F02AtanP6 q11EdgeS002G009082F02AtanSeries
    q11EdgeS002G009082F02AtanDown_exact q11EdgeS002G009082F02AtanUp_exact q11EdgeS002G009082F02AtanH0_exact q11EdgeS002G009082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082F02AtanDown = N3.frac (17601761847) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G009082F02AtanUp = N3.frac (35203523695) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G009082F02AtanH0 = N3.frac (970533886982304922409189458028417935246230946427551980123339877874979041079011671840545466462066847151737632933882411693) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_16bba253f104bb0e
  have hBridge7 : q11EdgeS002G009082F02AtanP6 = N3.frac (884450818034732349611671464308702864764724799306044758370718931496814464835966576437781834967248813496547154211015435843041) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3750ef6e8418cf91
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (17601761847 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17601761847 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G009082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (17601761847 : Int) * (970533886982304922409189458028417935246230946427551980123339877874979041079011671840545466462066847151737632933882411693 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (17083106343105744747382366324519214654387624423379185393344306216593445521189193357870597459240826302959036087129702107722194076971 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G009082F02AtanDown * q11EdgeS002G009082F02AtanH0) = N3.frac (17083106343105744747382366324519214654387624423379185393344306216593445521189193357870597459240826302959036087129702107722194076971) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (17601761847 : Int) * (884450818034732349611671464308702864764724799306044758370718931496814464835966576437781834967248813496547154211015435843041 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (15567892664431691392251384046367548315075333603879870704364054370381235449187439598509757472036170659959542365227876885750115354256727 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G009082F02AtanDown * q11EdgeS002G009082F02AtanP6) = N3.frac (15567892664431691392251384046367548315075333603879870704364054370381235449187439598509757472036170659959542365227876885750115354256727) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (15567892664431691392251384046367548315075333603879870704364054370381235449187439598509757472036170659959542365227876885750115354256727 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (15567892664431691392251384046367548315075333603879870704364054370381235449187439598509757472036170659959542365227876885750115354256727 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G009082F02AtanDown * q11EdgeS002G009082F02AtanP6) / (13 : Rat)) = N3.frac (15567892664431691392251384046367548315075333603879870704364054370381235449187439598509757472036170659959542365227876885750115354256727) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((17083106343105744747382366324519214654387624423379185393344306216593445521189193357870597459240826302959036087129702107722194076971 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (15567892664431691392251384046367548315075333603879870704364054370381235449187439598509757472036170659959542365227876885750115354256727 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (67119677096559694826605434727517276581712879748667854868158187557324783826684463957533429558565122141162374554175139904786978802970222813807875987083647017 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G009082F02AtanDown * q11EdgeS002G009082F02AtanH0) - ((q11EdgeS002G009082F02AtanDown * q11EdgeS002G009082F02AtanP6) / (13 : Rat))) = N3.frac (67119677096559694826605434727517276581712879748667854868158187557324783826684463957533429558565122141162374554175139904786978802970222813807875987083647017) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((17083106343105744747382366324519214654387624423379185393344306216593445521189193357870597459240826302959036087129702107722194076971 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (15567892664431691392251384046367548315075333603879870704364054370381235449187439598509757472036170659959542365227876885750115354256727 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (67119677096559694838592712079129678953746445464370867070766194432312284269044785822726980854439450632014887807642991312955826424195688015835464809861326807 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G009082F02AtanDown * q11EdgeS002G009082F02AtanH0) + ((q11EdgeS002G009082F02AtanDown * q11EdgeS002G009082F02AtanP6) / (13 : Rat))) = N3.frac (67119677096559694838592712079129678953746445464370867070766194432312284269044785822726980854439450632014887807642991312955826424195688015835464809861326807) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((35203523695 : Int) * 549755813888 - (17601761847 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G009082F02AtanUp - q11EdgeS002G009082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((67119677096559694838592712079129678953746445464370867070766194432312284269044785822726980854439450632014887807642991312955826424195688015835464809861326807 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (67119677098466964308115605282018459976099326001513412688934917651312538246452620973214398692415785110265959257307900222899996364087255046874873729289791447 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G009082F02AtanDown * q11EdgeS002G009082F02AtanH0) + ((q11EdgeS002G009082F02AtanDown * q11EdgeS002G009082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G009082F02AtanUp - q11EdgeS002G009082F02AtanDown)) = N3.frac (67119677098466964308115605282018459976099326001513412688934917651312538246452620973214398692415785110265959257307900222899996364087255046874873729289791447) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G009082F02AtanSeries.lo = N3.frac (67119677096559694826605434727517276581712879748667854868158187557324783826684463957533429558565122141162374554175139904786978802970222813807875987083647017) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7dcb30648658f93f
  have hBridge52 : q11EdgeS002G009082F02AtanSeries.hi = N3.frac (67119677098466964308115605282018459976099326001513412688934917651312538246452620973214398692415785110265959257307900222899996364087255046874873729289791447) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4ce9166713451165
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (67119677096559694826605434727517276581712879748667854868158187557324783826684463957533429558565122141162374554175139904786978802970222813807875987083647017 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (67119677096559694826605434727517276581712879748667854868158187557324783826684463957533429558565122141162374554175139904786978802970222813807875987083647017 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G009082F02AtanDown * q11EdgeS002G009082F02AtanH0) - ((q11EdgeS002G009082F02AtanDown * q11EdgeS002G009082F02AtanP6) / (13 : Rat))) = q11EdgeS002G009082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (67119677098466964308115605282018459976099326001513412688934917651312538246452620973214398692415785110265959257307900222899996364087255046874873729289791447 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (67119677098466964308115605282018459976099326001513412688934917651312538246452620973214398692415785110265959257307900222899996364087255046874873729289791447 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G009082F02AtanDown * q11EdgeS002G009082F02AtanH0) + ((q11EdgeS002G009082F02AtanDown * q11EdgeS002G009082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G009082F02AtanUp - q11EdgeS002G009082F02AtanDown)) = q11EdgeS002G009082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b18c4415e96f958d : q11EdgeS002G009082F02AtanShifted.lo = N3.frac (67119677096559694826605434727517276581712879748667854868158187557324783826684463957533429558565122141162374554175139904786978802970222813807875987083647017) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G009082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3da30bec8ee2bca4 : q11EdgeS002G009082F02AtanShifted.hi = N3.frac (67119677098466964308115605282018459976099326001513412688934917651312538246452620973214398692415785110265959257307900222899996364087255046874873729289791447) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G009082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082F02AtanShifted_exact : atanS q11EdgeS002G009082F02AtanReduced = q11EdgeS002G009082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G009082F02AtanReduced q11EdgeS002G009082F02AtanRatio q11EdgeS002G009082F02AtanIndex q11EdgeS002G009082F02AtanSeries q11EdgeS002G009082F02AtanShifted
    q11EdgeS002G009082F02AtanIndex_exact q11EdgeS002G009082F02AtanRatio_exact q11EdgeS002G009082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082F02AtanSeries.lo = N3.frac (67119677096559694826605434727517276581712879748667854868158187557324783826684463957533429558565122141162374554175139904786978802970222813807875987083647017) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7dcb30648658f93f
  have hBridge5 : q11EdgeS002G009082F02AtanSeries.hi = N3.frac (67119677098466964308115605282018459976099326001513412688934917651312538246452620973214398692415785110265959257307900222899996364087255046874873729289791447) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4ce9166713451165
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (67119677096559694826605434727517276581712879748667854868158187557324783826684463957533429558565122141162374554175139904786978802970222813807875987083647017 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (67119677096559694826605434727517276581712879748667854868158187557324783826684463957533429558565122141162374554175139904786978802970222813807875987083647017 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G009082F02AtanSeries.lo) = N3.frac (67119677096559694826605434727517276581712879748667854868158187557324783826684463957533429558565122141162374554175139904786978802970222813807875987083647017) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (67119677098466964308115605282018459976099326001513412688934917651312538246452620973214398692415785110265959257307900222899996364087255046874873729289791447 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (67119677098466964308115605282018459976099326001513412688934917651312538246452620973214398692415785110265959257307900222899996364087255046874873729289791447 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G009082F02AtanSeries.hi) = N3.frac (67119677098466964308115605282018459976099326001513412688934917651312538246452620973214398692415785110265959257307900222899996364087255046874873729289791447) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G009082F02AtanShifted.lo = N3.frac (67119677096559694826605434727517276581712879748667854868158187557324783826684463957533429558565122141162374554175139904786978802970222813807875987083647017) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b18c4415e96f958d
  have hBridge17 : q11EdgeS002G009082F02AtanShifted.hi = N3.frac (67119677098466964308115605282018459976099326001513412688934917651312538246452620973214398692415785110265959257307900222899996364087255046874873729289791447) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3da30bec8ee2bca4
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (67119677096559694826605434727517276581712879748667854868158187557324783826684463957533429558565122141162374554175139904786978802970222813807875987083647017 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (67119677096559694826605434727517276581712879748667854868158187557324783826684463957533429558565122141162374554175139904786978802970222813807875987083647017 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G009082F02AtanSeries.lo) = q11EdgeS002G009082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (67119677098466964308115605282018459976099326001513412688934917651312538246452620973214398692415785110265959257307900222899996364087255046874873729289791447 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (67119677098466964308115605282018459976099326001513412688934917651312538246452620973214398692415785110265959257307900222899996364087255046874873729289791447 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G009082F02AtanSeries.hi) = q11EdgeS002G009082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G009082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_f515f2804cd5d60c : q11EdgeS002G009082F02AtanPositive.lo = N3.frac (61549039032285973001251982362809804037061860970008098347761254033574288925887943959935688495263234761366426052435728409743824913261565710066093793591433642664296250358469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G009082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9345f47665f89129 : q11EdgeS002G009082F02AtanPositive.hi = N3.frac (61549039032322351279831608357486663035025054777414022637944456355501796317883202976467947576350234969330477784744518550168529232027481249855746092678460706435132545287483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G009082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082F02AtanPositive_exact : atanP q11EdgeS002G009082F02AtanMagnitude = q11EdgeS002G009082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G009082F02AtanMagnitude q11EdgeS002G009082F02AtanReduced q11EdgeS002G009082F02AtanShifted q11EdgeS002G009082F02AtanPositive
    q11EdgeS002G009082F02AtanReduced_exact q11EdgeS002G009082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082F02AtanMagnitude = N3.frac (1536721144286170229861) (49201843662500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (49201843662500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49201843662499999999 rfl
  have hInt7 : (1 : Int) * 49201843662500000000 < (1536721144286170229861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1487519300623670229860 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G009082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G009082F02AtanShifted.lo = N3.frac (67119677096559694826605434727517276581712879748667854868158187557324783826684463957533429558565122141162374554175139904786978802970222813807875987083647017) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b18c4415e96f958d
  have hBridge24 : q11EdgeS002G009082F02AtanShifted.hi = N3.frac (67119677098466964308115605282018459976099326001513412688934917651312538246452620973214398692415785110265959257307900222899996364087255046874873729289791447) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3da30bec8ee2bca4
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (67119677098466964308115605282018459976099326001513412688934917651312538246452620973214398692415785110265959257307900222899996364087255046874873729289791447 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (61549039032285973001251982362809804037061860970008098347761254033574288925887943959935688495263234761366426052435728409743824913261565710066093793591433642664296250358469 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G009082F02AtanShifted.hi) = N3.frac (61549039032285973001251982362809804037061860970008098347761254033574288925887943959935688495263234761366426052435728409743824913261565710066093793591433642664296250358469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (67119677096559694826605434727517276581712879748667854868158187557324783826684463957533429558565122141162374554175139904786978802970222813807875987083647017 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (61549039032322351279831608357486663035025054777414022637944456355501796317883202976467947576350234969330477784744518550168529232027481249855746092678460706435132545287483 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G009082F02AtanShifted.lo) = N3.frac (61549039032322351279831608357486663035025054777414022637944456355501796317883202976467947576350234969330477784744518550168529232027481249855746092678460706435132545287483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G009082F02AtanPositive.lo = N3.frac (61549039032285973001251982362809804037061860970008098347761254033574288925887943959935688495263234761366426052435728409743824913261565710066093793591433642664296250358469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f515f2804cd5d60c
  have hBridge46 : q11EdgeS002G009082F02AtanPositive.hi = N3.frac (61549039032322351279831608357486663035025054777414022637944456355501796317883202976467947576350234969330477784744518550168529232027481249855746092678460706435132545287483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9345f47665f89129
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (61549039032285973001251982362809804037061860970008098347761254033574288925887943959935688495263234761366426052435728409743824913261565710066093793591433642664296250358469 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (61549039032285973001251982362809804037061860970008098347761254033574288925887943959935688495263234761366426052435728409743824913261565710066093793591433642664296250358469 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G009082F02AtanShifted.hi) = q11EdgeS002G009082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (61549039032322351279831608357486663035025054777414022637944456355501796317883202976467947576350234969330477784744518550168529232027481249855746092678460706435132545287483 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (61549039032322351279831608357486663035025054777414022637944456355501796317883202976467947576350234969330477784744518550168529232027481249855746092678460706435132545287483 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G009082F02AtanShifted.lo) = q11EdgeS002G009082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G009082F02AtanValue_exact : atanI q11EdgeS002G009082F02AtanArgument = q11EdgeS002G009082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G009082F02AtanArgument q11EdgeS002G009082F02AtanMagnitude q11EdgeS002G009082F02AtanPositive q11EdgeS002G009082F02AtanValue
    q11EdgeS002G009082F02AtanMagnitude_exact q11EdgeS002G009082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082F02AtanArgument = N3.frac (1536721144286170229861) (49201843662500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (49201843662500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49201843662499999999 rfl
  have hInt7 : (0 : Int) * 49201843662500000000 ≤ (1536721144286170229861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1536721144286170229861 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G009082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G009082F02AtanPositive.lo = N3.frac (61549039032285973001251982362809804037061860970008098347761254033574288925887943959935688495263234761366426052435728409743824913261565710066093793591433642664296250358469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f515f2804cd5d60c
  have hBridge10 : q11EdgeS002G009082F02AtanPositive.hi = N3.frac (61549039032322351279831608357486663035025054777414022637944456355501796317883202976467947576350234969330477784744518550168529232027481249855746092678460706435132545287483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9345f47665f89129
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1691917324311 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (61549039032285973001251982362809804037061860970008098347761254033574288925887943959935688495263234761366426052435728409743824913261565710066093793591433642664296250358469 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14281430994406653948894827829833981662633503585607868013027793419849074187779369301768723146556891582350545200018987067563356098764025747644206274688691749133473697234944 rfl
  have hInt13 : (61549039032285973001251982362809804037061860970008098347761254033574288925887943959935688495263234761366426052435728409743824913261565710066093793591433642664296250358469 : Int) * 1099511627776 < ((1691917324311 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 25716908831082091313351301156059899579662134696729874348700412872438888827370523635708734890775018345726085303053371710271439724019559194328228492364108250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS002G009082F02AtanPositive.lo) = N3.frac (1691917324311) 1099511627776 := root129_rdn_cert (1691917324311 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1691917324313 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (61549039032322351279831608357486663035025054777414022637944456355501796317883202976467947576350234969330477784744518550168529232027481249855746092678460706435132545287483 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14281431465691279323085046813283592136988725588420287886156017570540864914754553424816839240630020737384372668492893779537538937034736815909697078873863023354471207927807 rfl
  have hInt17 : (61549039032322351279831608357486663035025054777414022637944456355501796317883202976467947576350234969330477784744518550168529232027481249855746092678460706435132545287483 : Int) * 1099511627776 ≤ (1691917324313 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 25716908359797465939161082172610289105306912693917454475572188721747098100395339512660618796701889190692257834579464998297256885748848126062737688178936976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS002G009082F02AtanPositive.hi) = N3.frac (1691917324313) 1099511627776 := root129_rup_cert (1691917324313 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G009082F02AtanValue.lo = N3.frac (1691917324311) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G009082F02AtanValue.hi = N3.frac (1691917324313) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1691917324311 : Int) * 1099511627776 = (1691917324311 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G009082F02AtanPositive.lo) = q11EdgeS002G009082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1691917324313 : Int) * 1099511627776 = (1691917324313 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G009082F02AtanPositive.hi) = q11EdgeS002G009082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G009082F02 : EV := ⟨⟨((1716312690083 : Rat) / 549755813888), ((3432625380293 : Rat) / 1099511627776)⟩, ⟨((1746682187215 : Rat) / 1099511627776), ((3493364374481 : Rat) / 2199023255552)⟩, ⟨((1691917324311 : Rat) / 1099511627776), ((1691917324313 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G009082F02AtU_exact : edge q11EdgeS002G009082F02U q11EdgeS002G009082Y = q11EdgeS002G009082F02 := by
  refine q11Edge082_exact q11EdgeS002G009082F02U q11EdgeS002G009082Y q11EdgeS002G009082F02LogArgument q11EdgeS002G009082F02AtanArgument q11EdgeS002G009082F02LogValue q11EdgeS002G009082F02AtanValue q11EdgeS002G009082F02
    q11EdgeS002G009082F02LogArgument_exact q11EdgeS002G009082F02AtanArgument_exact q11EdgeS002G009082F02LogValue_exact q11EdgeS002G009082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082F02U = N3.frac (1536721144286170229861) (313977208394829445000) := rfl
  have hBridge5 : q11EdgeS002G009082Y = N3.frac (9840368732500000) (62795441678965889) := rfl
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
  have hInt17 : 0 < (313977208394829445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 313977208394829444999 rfl
  have hInt18 : (0 : Int) * 313977208394829445000 ≤ (1536721144286170229861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1536721144286170229861 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G009082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62795441678965889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62795441678965888 rfl
  have hInt22 : (0 : Int) * 62795441678965889 ≤ (9840368732500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9840368732500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G009082F02LogValue.lo = N3.frac (1746682187215) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G009082F02LogValue.hi = N3.frac (3493364374481) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1746682187215 : Int) * (1099511627776 : Int) = (1746682187215 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082F02LogValue.lo) = N3.frac (1746682187215) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3493364374481 : Int) * (2199023255552 : Int) = (3493364374481 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082F02LogValue.hi) = N3.frac (3493364374481) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G009082F02AtanValue.lo = N3.frac (1691917324311) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G009082F02AtanValue.hi = N3.frac (1691917324313) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1746682187215 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (647170559439 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082F02LogValue.lo) - (1 : Rat)) = N3.frac (647170559439) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (345221591486763295173844664320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1536721144286170229861 : Int) * (647170559439 : Int) * (345221591486763295173844664320000 : Int) = (994520682649421025969930593207979 : Int) * 313977208394829445000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G009082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082F02LogValue.lo) - (1 : Rat))) = N3.frac (994520682649421025969930593207979) (345221591486763295173844664320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62795441678965889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2157634946792270594836529152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9840368732500000 : Int) * (1691917324311 : Int) * (2157634946792270594836529152 : Int) = (520284073003907078306484375 : Int) * 62795441678965889 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G009082Y * q11EdgeS002G009082F02AtanValue.lo) = N3.frac (520284073003907078306484375) (2157634946792270594836529152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (345221591486763295173844664320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2157634946792270594836529152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (345221591486763295173844664320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((994520682649421025969930593207979 : Int) * 2157634946792270594836529152 + (520284073003907078306484375 : Int) * 345221591486763295173844664320000) * (345221591486763295173844664320000 : Int) = (1077766134330046158498968093207979 : Int) * 345221591486763295173844664320000 * 2157634946792270594836529152 := rfl
  have hBridge57 : ((q11EdgeS002G009082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082F02AtanValue.lo)) = N3.frac (1077766134330046158498968093207979) (345221591486763295173844664320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3493364374481 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1294341118929 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082F02LogValue.hi) - (1 : Rat)) = N3.frac (1294341118929) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (690443182973526590347689328640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1536721144286170229861 : Int) * (1294341118929 : Int) * (690443182973526590347689328640000 : Int) = (1989041365377214830298455868138869 : Int) * 313977208394829445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G009082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082F02LogValue.hi) - (1 : Rat))) = N3.frac (1989041365377214830298455868138869) (690443182973526590347689328640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62795441678965889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2157634946792270594836529152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (9840368732500000 : Int) * (1691917324313 : Int) * (2157634946792270594836529152 : Int) = (520284073004522101352265625 : Int) * 62795441678965889 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G009082Y * q11EdgeS002G009082F02AtanValue.hi) = N3.frac (520284073004522101352265625) (2157634946792270594836529152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (690443182973526590347689328640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2157634946792270594836529152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (690443182973526590347689328640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1989041365377214830298455868138869 : Int) * 2157634946792270594836529152 + (520284073004522101352265625 : Int) * 690443182973526590347689328640000) * (690443182973526590347689328640000 : Int) = (2155532268738661902731180868138869 : Int) * 690443182973526590347689328640000 * 2157634946792270594836529152 := rfl
  have hBridge77 : ((q11EdgeS002G009082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082F02AtanValue.hi)) = N3.frac (2155532268738661902731180868138869) (690443182973526590347689328640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (345221591486763295173844664320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3432625380166 : Int) * 345221591486763295173844664320000 ≤ (1077766134330046158498968093207979 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 313721703442691058121224124104704 rfl
  have hInt80 : (1077766134330046158498968093207979 : Int) * 1099511627776 < ((3432625380166 : Int)+1) * 345221591486763295173844664320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31499888044072237052620540215295 rfl
  have hBridge81 : (rdn ((q11EdgeS002G009082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082F02AtanValue.lo))) = N3.frac (3432625380166) 1099511627776 := root129_rdn_cert (3432625380166 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (690443182973526590347689328640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3432625380293 : Int)-1) * 690443182973526590347689328640000 < (2155532268738661902731180868138869 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19775455466878251686502642745343 rfl
  have hInt84 : (2155532268738661902731180868138869 : Int) * 1099511627776 ≤ (3432625380293 : Int) * 690443182973526590347689328640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 670667727506648338661186685894656 rfl
  have hBridge85 : (rup ((q11EdgeS002G009082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082F02AtanValue.hi))) = N3.frac (3432625380293) 1099511627776 := root129_rup_cert (3432625380293 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G009082F02.g.lo = N3.frac (1716312690083) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3432625380166 : Int) * 549755813888 = (1716312690083 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G009082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082F02AtanValue.lo))) = q11EdgeS002G009082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G009082F02.g.hi = N3.frac (3432625380293) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3432625380293 : Int) * 1099511627776 = (3432625380293 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G009082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082F02AtanValue.hi))) = q11EdgeS002G009082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G009082F02.l.lo = N3.frac (1746682187215) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1746682187215 : Int) * 1099511627776 = (1746682187215 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082F02LogValue.lo) = q11EdgeS002G009082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G009082F02.l.hi = N3.frac (3493364374481) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3493364374481 : Int) * 2199023255552 = (3493364374481 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082F02LogValue.hi) = q11EdgeS002G009082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G009082F02.a.lo = N3.frac (1691917324311) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1691917324311 : Int) * 1099511627776 = (1691917324311 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G009082F02AtanValue.lo = q11EdgeS002G009082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G009082F02.a.hi = N3.frac (1691917324313) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1691917324313 : Int) * 1099511627776 = (1691917324313 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G009082F02AtanValue.hi = q11EdgeS002G009082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G009082F02_exact : edge (q11EdgeS002G009082X + frequencyEdge 2) q11EdgeS002G009082Y = q11EdgeS002G009082F02 := by
  rw [q11EdgeS002G009082F02U_exact]
  exact q11EdgeS002G009082F02AtU_exact

end Li2Lean.P0.Q11Data
end
