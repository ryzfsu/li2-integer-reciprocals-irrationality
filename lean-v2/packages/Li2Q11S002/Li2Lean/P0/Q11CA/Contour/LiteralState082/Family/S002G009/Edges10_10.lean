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
def q11EdgeS002G009082F01U : Rat := ((1222743935891340784861 : Rat) / 313977208394829445000)
def q11EdgeS002G009082F01LogArgument : Rat := ((1497523554178836394622249780826623486789321 : Rat) / 98581687391410157710469410639008025000000)
def q11EdgeS002G009082F01AtanArgument : Rat := ((4757758505413777373 : Rat) / 191446862500000000)
theorem q11EdgeS002G009082F01U_exact : q11EdgeS002G009082X + frequencyEdge 1 = q11EdgeS002G009082F01U := by
  have hBridge1 : q11EdgeS002G009082X = N3.frac (751778123299096617361) (313977208394829445000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751778123299096617361 : Int) * 2 + (3 : Int) * 313977208394829445000) * (313977208394829445000 : Int) = (1222743935891340784861 : Int) * 313977208394829445000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G009082X + frequencyEdge 1) = N3.frac (1222743935891340784861) (313977208394829445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G009082F01U = N3.frac (1222743935891340784861) (313977208394829445000) := rfl
  have hInt9 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1222743935891340784861 : Int) * 313977208394829445000 = (1222743935891340784861 : Int) * 313977208394829445000 := rfl
  have hBridge12 : (q11EdgeS002G009082X + frequencyEdge 1) = q11EdgeS002G009082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G009082F01LogArgument_exact : q11EdgeS002G009082F01U ^ 2 + q11EdgeS002G009082Y ^ 2 = q11EdgeS002G009082F01LogArgument := by
  have hBridge1 : q11EdgeS002G009082F01U = N3.frac (1222743935891340784861) (313977208394829445000) := rfl
  have hInt2 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1222743935891340784861 : Int) * (1222743935891340784861 : Int) * (98581687391410157710469410639008025000000 : Int) = (1495102732759047303208343530826623486789321 : Int) * 313977208394829445000 * 313977208394829445000 := rfl
  have hBridge6 : (q11EdgeS002G009082F01U * q11EdgeS002G009082F01U) = N3.frac (1495102732759047303208343530826623486789321) (98581687391410157710469410639008025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F01U ^ 2) = (q11EdgeS002G009082F01U * q11EdgeS002G009082F01U) := pow_two q11EdgeS002G009082F01U
  have hBridge8 : (q11EdgeS002G009082F01U ^ 2) = N3.frac (1495102732759047303208343530826623486789321) (98581687391410157710469410639008025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1495102732759047303208343530826623486789321 : Int) * 3943267495656406308418776425560321 + (96832856791563656556250000000000 : Int) * 98581687391410157710469410639008025000000) * (98581687391410157710469410639008025000000 : Int) = (1497523554178836394622249780826623486789321 : Int) * 98581687391410157710469410639008025000000 * 3943267495656406308418776425560321 := rfl
  have hBridge21 : ((q11EdgeS002G009082F01U ^ 2) + (q11EdgeS002G009082Y ^ 2)) = N3.frac (1497523554178836394622249780826623486789321) (98581687391410157710469410639008025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G009082F01LogArgument = N3.frac (1497523554178836394622249780826623486789321) (98581687391410157710469410639008025000000) := rfl
  have hInt23 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1497523554178836394622249780826623486789321 : Int) * 98581687391410157710469410639008025000000 = (1497523554178836394622249780826623486789321 : Int) * 98581687391410157710469410639008025000000 := rfl
  have hBridge26 : ((q11EdgeS002G009082F01U ^ 2) + (q11EdgeS002G009082Y ^ 2)) = q11EdgeS002G009082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G009082F01AtanArgument_exact : q11EdgeS002G009082F01U / q11EdgeS002G009082Y = q11EdgeS002G009082F01AtanArgument := by
  have hBridge1 : q11EdgeS002G009082F01U = N3.frac (1222743935891340784861) (313977208394829445000) := rfl
  have hBridge2 : q11EdgeS002G009082Y = N3.frac (9840368732500000) (62795441678965889) := rfl
  have hInt3 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62795441678965889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (191446862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (9840368732500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1222743935891340784861 : Int) * 62795441678965889 * (191446862500000000 : Int) = (4757758505413777373 : Int) * 313977208394829445000 * (9840368732500000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G009082F01U / q11EdgeS002G009082Y) = N3.frac (4757758505413777373) (191446862500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G009082F01AtanArgument = N3.frac (4757758505413777373) (191446862500000000) := rfl
  have hInt10 : (191446862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (191446862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4757758505413777373 : Int) * 191446862500000000 = (4757758505413777373 : Int) * 191446862500000000 := rfl
  have hBridge13 : (q11EdgeS002G009082F01U / q11EdgeS002G009082Y) = q11EdgeS002G009082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G009082F01LogK : Int := 4
def q11EdgeS002G009082F01LogDown : Rat := ((1043896059867 : Rat) / 1099511627776)
def q11EdgeS002G009082F01LogUp : Rat := ((260974014967 : Rat) / 274877906944)
def q11EdgeS002G009082F01LogY : Rat := ((-55615567909 : Rat) / 2143407687643)
theorem q11EdgeS002G009082F01LogK_exact : logRed q11EdgeS002G009082F01LogArgument = q11EdgeS002G009082F01LogK := by
  have hBridge1 : q11EdgeS002G009082F01LogArgument = N3.frac (1497523554178836394622249780826623486789321) (98581687391410157710469410639008025000000) := rfl
  have hInt2 : (98581687391410157710469410639008025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (13783761003437103897092077261196375265081 : Int) * 1497523554178836394622249780826623486789321 + (-209384798678312728537266371287863765644039 : Int) * 98581687391410157710469410639008025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G009082F01LogArgument.num = (1497523554178836394622249780826623486789321 : Int) ∧ q11EdgeS002G009082F01LogArgument.den = (98581687391410157710469410639008025000000 : Nat) := N3.canonical hInt2 (13783761003437103897092077261196375265081) (-209384798678312728537266371287863765644039) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1497523554178836394622249780826623486789321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1497523554178836394622249780826623486789321 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1497523554178836394622249780826623486789321 = 140 := N3.log2 hInt5 hInt6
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
  have hInt21 : (1497523554178836394622249780826623486789321 : Int) * 1 * (1577306998262562523367510570224128400000000 : Int) = (1497523554178836394622249780826623486789321 : Int) * 98581687391410157710469410639008025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G009082F01LogArgument / pow2z (4 : Int)) = N3.frac (1497523554178836394622249780826623486789321) (1577306998262562523367510570224128400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1577306998262562523367510570224128400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1577306998262562523367510570224128399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1497523554178836394622249780826623486789321 : Int) * 3 ≤ (4 : Int) * 1577306998262562523367510570224128400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1816657330513740909603292938416643139632037 rfl
  have hBridge42 : (q11EdgeS002G009082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1577306998262562523367510570224128400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1577306998262562523367510570224128399999999 rfl
  have hInt45 : (2 : Int) * 1577306998262562523367510570224128400000000 ≤ (1497523554178836394622249780826623486789321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1337956666011384137131728202031613660367963 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G009082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 136 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G009082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G009082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1497523554178836394622249780826623486789321 : Int) - (Nat.log2 98581687391410157710469410639008025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G009082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS002G009082F01LogDown_exact : rdn (q11EdgeS002G009082F01LogArgument / pow2z q11EdgeS002G009082F01LogK) = q11EdgeS002G009082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G009082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G009082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G009082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082F01LogArgument = N3.frac (1497523554178836394622249780826623486789321) (98581687391410157710469410639008025000000) := rfl
  have hInt10 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1577306998262562523367510570224128400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1497523554178836394622249780826623486789321 : Int) * 1 * (1577306998262562523367510570224128400000000 : Int) = (1497523554178836394622249780826623486789321 : Int) * 98581687391410157710469410639008025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082F01LogArgument / pow2z q11EdgeS002G009082F01LogK) = N3.frac (1497523554178836394622249780826623486789321) (1577306998262562523367510570224128400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1577306998262562523367510570224128400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1043896059867 : Int) * 1577306998262562523367510570224128400000000 ≤ (1497523554178836394622249780826623486789321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1139298382619548486497976943304241883780096 rfl
  have hInt18 : (1497523554178836394622249780826623486789321 : Int) * 1099511627776 < ((1043896059867 : Int)+1) * 1577306998262562523367510570224128400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 438008615643014036869533626919886516219903 rfl
  have hBridge19 : (rdn (q11EdgeS002G009082F01LogArgument / pow2z q11EdgeS002G009082F01LogK)) = N3.frac (1043896059867) 1099511627776 := root129_rdn_cert (1043896059867 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G009082F01LogDown = N3.frac (1043896059867) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1043896059867 : Int) * 1099511627776 = (1043896059867 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G009082F01LogArgument / pow2z q11EdgeS002G009082F01LogK)) = q11EdgeS002G009082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G009082F01LogUp_exact : rup (q11EdgeS002G009082F01LogArgument / pow2z q11EdgeS002G009082F01LogK) = q11EdgeS002G009082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G009082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G009082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G009082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082F01LogArgument = N3.frac (1497523554178836394622249780826623486789321) (98581687391410157710469410639008025000000) := rfl
  have hInt10 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1577306998262562523367510570224128400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1497523554178836394622249780826623486789321 : Int) * 1 * (1577306998262562523367510570224128400000000 : Int) = (1497523554178836394622249780826623486789321 : Int) * 98581687391410157710469410639008025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082F01LogArgument / pow2z q11EdgeS002G009082F01LogK) = N3.frac (1497523554178836394622249780826623486789321) (1577306998262562523367510570224128400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1577306998262562523367510570224128400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1043896059868 : Int)-1) * 1577306998262562523367510570224128400000000 < (1497523554178836394622249780826623486789321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1139298382619548486497976943304241883780095 rfl
  have hInt18 : (1497523554178836394622249780826623486789321 : Int) * 1099511627776 ≤ (1043896059868 : Int) * 1577306998262562523367510570224128400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 438008615643014036869533626919886516219904 rfl
  have hBridge19 : (rup (q11EdgeS002G009082F01LogArgument / pow2z q11EdgeS002G009082F01LogK)) = N3.frac (1043896059868) 1099511627776 := root129_rup_cert (1043896059868 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G009082F01LogUp = N3.frac (260974014967) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1043896059868 : Int) * 274877906944 = (260974014967 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G009082F01LogArgument / pow2z q11EdgeS002G009082F01LogK)) = q11EdgeS002G009082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G009082F01LogY_exact : logCoordinate q11EdgeS002G009082F01LogDown = q11EdgeS002G009082F01LogY := by
  have hBridge1 : q11EdgeS002G009082F01LogDown = N3.frac (1043896059867) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1043896059867 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-55615567909 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G009082F01LogDown - (1 : Rat)) = N3.frac (-55615567909) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1043896059867 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2143407687643 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G009082F01LogDown + (1 : Rat)) = N3.frac (2143407687643) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2143407687643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2143407687643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-55615567909 : Int) * 1099511627776 * (2143407687643 : Int) = (-55615567909 : Int) * 1099511627776 * (2143407687643 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G009082F01LogDown - (1 : Rat)) / (q11EdgeS002G009082F01LogDown + (1 : Rat))) = N3.frac (-55615567909) (2143407687643) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G009082F01LogDown = ((q11EdgeS002G009082F01LogDown - (1 : Rat)) / (q11EdgeS002G009082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G009082F01LogDown = N3.frac (-55615567909) (2143407687643) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G009082F01LogY = N3.frac (-55615567909) (2143407687643) := rfl
  have hInt23 : (2143407687643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2143407687643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-55615567909 : Int) * 2143407687643 = (-55615567909 : Int) * 2143407687643 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G009082F01LogDown = q11EdgeS002G009082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G009082F01LogH0 : Rat := ((644845817136263627088281557989825515918182806117171363351136153648599314378771035397228152701684002994508326269020186559543972 : Rat) / 644701074723100381742698340748079019221117617346524720763783330562524880879137599118753804591814958249476379965586258509958435)
def q11EdgeS002G009082F01LogH1 : Rat := ((46795388410273714938881626595941788679598940254071059076254056144283415548634003532872520696801487977 : Rat) / 140329450983521405697904871105736118040799404148547296969414381296554119926159646614063952659760708315)
def q11EdgeS002G009082F01LogH2 : Rat := ((6111927095836515076442263320809396301267219848701909346320331730827356404512 : Rat) / 30544938709454484289921018039433960451795767278885094156903419319003254212435)
def q11EdgeS002G009082F01LogH3 : Rat := ((190059301284888229416114544160685870004271016071005 : Rat) / 1329718422220422466157656689344284266370753017430863)
def q11EdgeS002G009082F01LogH4 : Rat := ((4596727226587527283594588 : Rat) / 41347768639024010294059041)
def q11EdgeS002G009082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G009082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G009082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G009082F01LogP1 : Rat := ((3093091393840590632281 : Rat) / 4594196515447112254895449)
def q11EdgeS002G009082F01LogP2 : Rat := ((9567214370650727749196170725944571359262961 : Rat) / 21106641622546388351708836338798162958265920911601)
def q11EdgeS002G009082F01LogP3 : Rat := ((29592268432887788587218103069087316606436345502637048993134244041 : Rat) / 96968059395093600920384184252171303021573864377412997323502918473026203849)
def q11EdgeS002G009082F01LogP4 : Rat := ((91531590813985800646558167640034384334527762768382873943823494102773327739337146487521 : Rat) / 445490320582607637136205940018209898542220330630308879267982162846203555321141735282742706856383201)
def q11EdgeS002G009082F01LogP5 : Rat := ((283115575811277941800096999024487825152163152474772173449267746084804948443024781685763235328528595666265401 : Rat) / 2046670078486032957913328065866917521336881324909602288138994700198491685330595552757948586005761772220559936398686534952249)
def q11EdgeS002G009082F01LogP6 : Rat := ((875702351004087094992436468876144543928569623398307858705472138748564209470814656976218101571893033650574661275288622888544009681 : Rat) / 9402804542850400365239489250698637904620087984117769052278622958057742154013875241481526526270427269682621577506309840933489600982452291795702414801)
theorem q11EdgeS002G009082F01LogH6_exact : hsum (q11EdgeS002G009082F01LogY ^ 2) 6 0 = q11EdgeS002G009082F01LogH6 := by
  have hBridge1 : q11EdgeS002G009082F01LogY = N3.frac (-55615567909) (2143407687643) := rfl
  have hInt2 : (2143407687643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2143407687643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4594196515447112254895449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-55615567909 : Int) * (-55615567909 : Int) * (4594196515447112254895449 : Int) = (3093091393840590632281 : Int) * 2143407687643 * 2143407687643 := rfl
  have hBridge6 : (q11EdgeS002G009082F01LogY * q11EdgeS002G009082F01LogY) = N3.frac (3093091393840590632281) (4594196515447112254895449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F01LogY ^ 2) = (q11EdgeS002G009082F01LogY * q11EdgeS002G009082F01LogY) := pow_two q11EdgeS002G009082F01LogY
  have hBridge8 : (q11EdgeS002G009082F01LogY ^ 2) = N3.frac (3093091393840590632281) (4594196515447112254895449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G009082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G009082F01LogH5_exact : hsum (q11EdgeS002G009082F01LogY ^ 2) 5 1 = q11EdgeS002G009082F01LogH5 := by
  have hBridge1 : q11EdgeS002G009082F01LogY = N3.frac (-55615567909) (2143407687643) := rfl
  have hInt2 : (2143407687643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2143407687643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4594196515447112254895449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-55615567909 : Int) * (-55615567909 : Int) * (4594196515447112254895449 : Int) = (3093091393840590632281 : Int) * 2143407687643 * 2143407687643 := rfl
  have hBridge6 : (q11EdgeS002G009082F01LogY * q11EdgeS002G009082F01LogY) = N3.frac (3093091393840590632281) (4594196515447112254895449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F01LogY ^ 2) = (q11EdgeS002G009082F01LogY * q11EdgeS002G009082F01LogY) := pow_two q11EdgeS002G009082F01LogY
  have hBridge8 : (q11EdgeS002G009082F01LogY ^ 2) = N3.frac (3093091393840590632281) (4594196515447112254895449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4594196515447112254895449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3093091393840590632281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4594196515447112254895449 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G009082F01LogY ^ 2) * q11EdgeS002G009082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G009082F01LogY ^ 2) * q11EdgeS002G009082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G009082F01LogY ^ 2) * q11EdgeS002G009082F01LogH6)) = q11EdgeS002G009082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082F01LogY ^ 2) 5 0 q11EdgeS002G009082F01LogH6 q11EdgeS002G009082F01LogH5 q11EdgeS002G009082F01LogH6_exact hBridge32
theorem q11EdgeS002G009082F01LogH4_exact : hsum (q11EdgeS002G009082F01LogY ^ 2) 4 2 = q11EdgeS002G009082F01LogH4 := by
  have hBridge1 : q11EdgeS002G009082F01LogY = N3.frac (-55615567909) (2143407687643) := rfl
  have hInt2 : (2143407687643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2143407687643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4594196515447112254895449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-55615567909 : Int) * (-55615567909 : Int) * (4594196515447112254895449 : Int) = (3093091393840590632281 : Int) * 2143407687643 * 2143407687643 := rfl
  have hBridge6 : (q11EdgeS002G009082F01LogY * q11EdgeS002G009082F01LogY) = N3.frac (3093091393840590632281) (4594196515447112254895449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F01LogY ^ 2) = (q11EdgeS002G009082F01LogY * q11EdgeS002G009082F01LogY) := pow_two q11EdgeS002G009082F01LogY
  have hBridge8 : (q11EdgeS002G009082F01LogY ^ 2) = N3.frac (3093091393840590632281) (4594196515447112254895449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082F01LogH4 = N3.frac (4596727226587527283594588) (41347768639024010294059041) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4594196515447112254895449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4594196515447112254895449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3093091393840590632281 : Int) * (1 : Int) * (4594196515447112254895449 : Int) = (281190126712780966571 : Int) * 4594196515447112254895449 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G009082F01LogY ^ 2) * q11EdgeS002G009082F01LogH5) = N3.frac (281190126712780966571) (4594196515447112254895449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4594196515447112254895449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (41347768639024010294059041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4594196515447112254895449 + (281190126712780966571 : Int) * 9) * (41347768639024010294059041 : Int) = (4596727226587527283594588 : Int) * 9 * 4594196515447112254895449 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G009082F01LogY ^ 2) * q11EdgeS002G009082F01LogH5)) = N3.frac (4596727226587527283594588) (41347768639024010294059041) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (41347768639024010294059041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (41347768639024010294059041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4596727226587527283594588 : Int) * 41347768639024010294059041 = (4596727226587527283594588 : Int) * 41347768639024010294059041 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G009082F01LogY ^ 2) * q11EdgeS002G009082F01LogH5)) = q11EdgeS002G009082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082F01LogY ^ 2) 4 1 q11EdgeS002G009082F01LogH5 q11EdgeS002G009082F01LogH4 q11EdgeS002G009082F01LogH5_exact hBridge32
theorem q11EdgeS002G009082F01LogH3_exact : hsum (q11EdgeS002G009082F01LogY ^ 2) 3 3 = q11EdgeS002G009082F01LogH3 := by
  have hBridge1 : q11EdgeS002G009082F01LogY = N3.frac (-55615567909) (2143407687643) := rfl
  have hInt2 : (2143407687643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2143407687643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4594196515447112254895449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-55615567909 : Int) * (-55615567909 : Int) * (4594196515447112254895449 : Int) = (3093091393840590632281 : Int) * 2143407687643 * 2143407687643 := rfl
  have hBridge6 : (q11EdgeS002G009082F01LogY * q11EdgeS002G009082F01LogY) = N3.frac (3093091393840590632281) (4594196515447112254895449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F01LogY ^ 2) = (q11EdgeS002G009082F01LogY * q11EdgeS002G009082F01LogY) := pow_two q11EdgeS002G009082F01LogY
  have hBridge8 : (q11EdgeS002G009082F01LogY ^ 2) = N3.frac (3093091393840590632281) (4594196515447112254895449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082F01LogH3 = N3.frac (190059301284888229416114544160685870004271016071005) (1329718422220422466157656689344284266370753017430863) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082F01LogH4 = N3.frac (4596727226587527283594588) (41347768639024010294059041) := rfl
  have hInt19 : (4594196515447112254895449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (41347768639024010294059041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (189959774602917495165379527049183466624393288204409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3093091393840590632281 : Int) * (4596727226587527283594588 : Int) * (189959774602917495165379527049183466624393288204409 : Int) = (14218097424390607247859587357486197125389695228 : Int) * 4594196515447112254895449 * 41347768639024010294059041 := rfl
  have hBridge23 : ((q11EdgeS002G009082F01LogY ^ 2) * q11EdgeS002G009082F01LogH4) = N3.frac (14218097424390607247859587357486197125389695228) (189959774602917495165379527049183466624393288204409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (189959774602917495165379527049183466624393288204409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1329718422220422466157656689344284266370753017430863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 189959774602917495165379527049183466624393288204409 + (14218097424390607247859587357486197125389695228 : Int) * 7) * (1329718422220422466157656689344284266370753017430863 : Int) = (190059301284888229416114544160685870004271016071005 : Int) * 7 * 189959774602917495165379527049183466624393288204409 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G009082F01LogY ^ 2) * q11EdgeS002G009082F01LogH4)) = N3.frac (190059301284888229416114544160685870004271016071005) (1329718422220422466157656689344284266370753017430863) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1329718422220422466157656689344284266370753017430863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1329718422220422466157656689344284266370753017430863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (190059301284888229416114544160685870004271016071005 : Int) * 1329718422220422466157656689344284266370753017430863 = (190059301284888229416114544160685870004271016071005 : Int) * 1329718422220422466157656689344284266370753017430863 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G009082F01LogY ^ 2) * q11EdgeS002G009082F01LogH4)) = q11EdgeS002G009082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082F01LogY ^ 2) 3 2 q11EdgeS002G009082F01LogH4 q11EdgeS002G009082F01LogH3 q11EdgeS002G009082F01LogH4_exact hBridge32
theorem q11EdgeS002G009082F01LogH2_exact : hsum (q11EdgeS002G009082F01LogY ^ 2) 2 4 = q11EdgeS002G009082F01LogH2 := by
  have hBridge1 : q11EdgeS002G009082F01LogY = N3.frac (-55615567909) (2143407687643) := rfl
  have hInt2 : (2143407687643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2143407687643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4594196515447112254895449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-55615567909 : Int) * (-55615567909 : Int) * (4594196515447112254895449 : Int) = (3093091393840590632281 : Int) * 2143407687643 * 2143407687643 := rfl
  have hBridge6 : (q11EdgeS002G009082F01LogY * q11EdgeS002G009082F01LogY) = N3.frac (3093091393840590632281) (4594196515447112254895449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F01LogY ^ 2) = (q11EdgeS002G009082F01LogY * q11EdgeS002G009082F01LogY) := pow_two q11EdgeS002G009082F01LogY
  have hBridge8 : (q11EdgeS002G009082F01LogY ^ 2) = N3.frac (3093091393840590632281) (4594196515447112254895449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082F01LogH2 = N3.frac (6111927095836515076442263320809396301267219848701909346320331730827356404512) (30544938709454484289921018039433960451795767278885094156903419319003254212435) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082F01LogH3 = N3.frac (190059301284888229416114544160685870004271016071005) (1329718422220422466157656689344284266370753017430863) := rfl
  have hInt19 : (4594196515447112254895449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1329718422220422466157656689344284266370753017430863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6108987741890896857984203607886792090359153455777018831380683863800650842487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3093091393840590632281 : Int) * (190059301284888229416114544160685870004271016071005 : Int) * (6108987741890896857984203607886792090359153455777018831380683863800650842487 : Int) = (587870789123643691611942584520842181613278584978102987929573405341112405 : Int) * 4594196515447112254895449 * 1329718422220422466157656689344284266370753017430863 := rfl
  have hBridge23 : ((q11EdgeS002G009082F01LogY ^ 2) * q11EdgeS002G009082F01LogH3) = N3.frac (587870789123643691611942584520842181613278584978102987929573405341112405) (6108987741890896857984203607886792090359153455777018831380683863800650842487) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6108987741890896857984203607886792090359153455777018831380683863800650842487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (30544938709454484289921018039433960451795767278885094156903419319003254212435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6108987741890896857984203607886792090359153455777018831380683863800650842487 + (587870789123643691611942584520842181613278584978102987929573405341112405 : Int) * 5) * (30544938709454484289921018039433960451795767278885094156903419319003254212435 : Int) = (6111927095836515076442263320809396301267219848701909346320331730827356404512 : Int) * 5 * 6108987741890896857984203607886792090359153455777018831380683863800650842487 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G009082F01LogY ^ 2) * q11EdgeS002G009082F01LogH3)) = N3.frac (6111927095836515076442263320809396301267219848701909346320331730827356404512) (30544938709454484289921018039433960451795767278885094156903419319003254212435) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (30544938709454484289921018039433960451795767278885094156903419319003254212435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30544938709454484289921018039433960451795767278885094156903419319003254212435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6111927095836515076442263320809396301267219848701909346320331730827356404512 : Int) * 30544938709454484289921018039433960451795767278885094156903419319003254212435 = (6111927095836515076442263320809396301267219848701909346320331730827356404512 : Int) * 30544938709454484289921018039433960451795767278885094156903419319003254212435 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G009082F01LogY ^ 2) * q11EdgeS002G009082F01LogH3)) = q11EdgeS002G009082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082F01LogY ^ 2) 2 3 q11EdgeS002G009082F01LogH3 q11EdgeS002G009082F01LogH2 q11EdgeS002G009082F01LogH3_exact hBridge32
theorem q11EdgeS002G009082F01LogH1_exact : hsum (q11EdgeS002G009082F01LogY ^ 2) 1 5 = q11EdgeS002G009082F01LogH1 := by
  have hBridge1 : q11EdgeS002G009082F01LogY = N3.frac (-55615567909) (2143407687643) := rfl
  have hInt2 : (2143407687643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2143407687643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4594196515447112254895449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-55615567909 : Int) * (-55615567909 : Int) * (4594196515447112254895449 : Int) = (3093091393840590632281 : Int) * 2143407687643 * 2143407687643 := rfl
  have hBridge6 : (q11EdgeS002G009082F01LogY * q11EdgeS002G009082F01LogY) = N3.frac (3093091393840590632281) (4594196515447112254895449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F01LogY ^ 2) = (q11EdgeS002G009082F01LogY * q11EdgeS002G009082F01LogY) := pow_two q11EdgeS002G009082F01LogY
  have hBridge8 : (q11EdgeS002G009082F01LogY ^ 2) = N3.frac (3093091393840590632281) (4594196515447112254895449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082F01LogH1 = N3.frac (46795388410273714938881626595941788679598940254071059076254056144283415548634003532872520696801487977) (140329450983521405697904871105736118040799404148547296969414381296554119926159646614063952659760708315) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082F01LogH2 = N3.frac (6111927095836515076442263320809396301267219848701909346320331730827356404512) (30544938709454484289921018039433960451795767278885094156903419319003254212435) := rfl
  have hInt19 : (4594196515447112254895449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (30544938709454484289921018039433960451795767278885094156903419319003254212435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (140329450983521405697904871105736118040799404148547296969414381296554119926159646614063952659760708315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3093091393840590632281 : Int) * (6111927095836515076442263320809396301267219848701909346320331730827356404512 : Int) * (140329450983521405697904871105736118040799404148547296969414381296554119926159646614063952659760708315 : Int) = (18904749099913039580002894029749332665805537888626753115929045432042239914121328184536476881251872 : Int) * 4594196515447112254895449 * 30544938709454484289921018039433960451795767278885094156903419319003254212435 := rfl
  have hBridge23 : ((q11EdgeS002G009082F01LogY ^ 2) * q11EdgeS002G009082F01LogH2) = N3.frac (18904749099913039580002894029749332665805537888626753115929045432042239914121328184536476881251872) (140329450983521405697904871105736118040799404148547296969414381296554119926159646614063952659760708315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (140329450983521405697904871105736118040799404148547296969414381296554119926159646614063952659760708315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (140329450983521405697904871105736118040799404148547296969414381296554119926159646614063952659760708315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 140329450983521405697904871105736118040799404148547296969414381296554119926159646614063952659760708315 + (18904749099913039580002894029749332665805537888626753115929045432042239914121328184536476881251872 : Int) * 3) * (140329450983521405697904871105736118040799404148547296969414381296554119926159646614063952659760708315 : Int) = (46795388410273714938881626595941788679598940254071059076254056144283415548634003532872520696801487977 : Int) * 3 * 140329450983521405697904871105736118040799404148547296969414381296554119926159646614063952659760708315 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G009082F01LogY ^ 2) * q11EdgeS002G009082F01LogH2)) = N3.frac (46795388410273714938881626595941788679598940254071059076254056144283415548634003532872520696801487977) (140329450983521405697904871105736118040799404148547296969414381296554119926159646614063952659760708315) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (140329450983521405697904871105736118040799404148547296969414381296554119926159646614063952659760708315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (140329450983521405697904871105736118040799404148547296969414381296554119926159646614063952659760708315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (46795388410273714938881626595941788679598940254071059076254056144283415548634003532872520696801487977 : Int) * 140329450983521405697904871105736118040799404148547296969414381296554119926159646614063952659760708315 = (46795388410273714938881626595941788679598940254071059076254056144283415548634003532872520696801487977 : Int) * 140329450983521405697904871105736118040799404148547296969414381296554119926159646614063952659760708315 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G009082F01LogY ^ 2) * q11EdgeS002G009082F01LogH2)) = q11EdgeS002G009082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082F01LogY ^ 2) 1 4 q11EdgeS002G009082F01LogH2 q11EdgeS002G009082F01LogH1 q11EdgeS002G009082F01LogH2_exact hBridge32
theorem q11EdgeS002G009082F01LogH0_exact : hsum (q11EdgeS002G009082F01LogY ^ 2) 0 6 = q11EdgeS002G009082F01LogH0 := by
  have hBridge1 : q11EdgeS002G009082F01LogY = N3.frac (-55615567909) (2143407687643) := rfl
  have hInt2 : (2143407687643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2143407687643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4594196515447112254895449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-55615567909 : Int) * (-55615567909 : Int) * (4594196515447112254895449 : Int) = (3093091393840590632281 : Int) * 2143407687643 * 2143407687643 := rfl
  have hBridge6 : (q11EdgeS002G009082F01LogY * q11EdgeS002G009082F01LogY) = N3.frac (3093091393840590632281) (4594196515447112254895449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F01LogY ^ 2) = (q11EdgeS002G009082F01LogY * q11EdgeS002G009082F01LogY) := pow_two q11EdgeS002G009082F01LogY
  have hBridge8 : (q11EdgeS002G009082F01LogY ^ 2) = N3.frac (3093091393840590632281) (4594196515447112254895449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082F01LogH0 = N3.frac (644845817136263627088281557989825515918182806117171363351136153648599314378771035397228152701684002994508326269020186559543972) (644701074723100381742698340748079019221117617346524720763783330562524880879137599118753804591814958249476379965586258509958435) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082F01LogH1 = N3.frac (46795388410273714938881626595941788679598940254071059076254056144283415548634003532872520696801487977) (140329450983521405697904871105736118040799404148547296969414381296554119926159646614063952659760708315) := rfl
  have hInt19 : (4594196515447112254895449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (140329450983521405697904871105736118040799404148547296969414381296554119926159646614063952659760708315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (644701074723100381742698340748079019221117617346524720763783330562524880879137599118753804591814958249476379965586258509958435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3093091393840590632281 : Int) * (46795388410273714938881626595941788679598940254071059076254056144283415548634003532872520696801487977 : Int) * (644701074723100381742698340748079019221117617346524720763783330562524880879137599118753804591814958249476379965586258509958435 : Int) = (144742413163245345583217241746496697065188770646642587352823086074433499633436278474348109869044745031946303433928049585537 : Int) * 4594196515447112254895449 * 140329450983521405697904871105736118040799404148547296969414381296554119926159646614063952659760708315 := rfl
  have hBridge23 : ((q11EdgeS002G009082F01LogY ^ 2) * q11EdgeS002G009082F01LogH1) = N3.frac (144742413163245345583217241746496697065188770646642587352823086074433499633436278474348109869044745031946303433928049585537) (644701074723100381742698340748079019221117617346524720763783330562524880879137599118753804591814958249476379965586258509958435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (644701074723100381742698340748079019221117617346524720763783330562524880879137599118753804591814958249476379965586258509958435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (644701074723100381742698340748079019221117617346524720763783330562524880879137599118753804591814958249476379965586258509958435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 644701074723100381742698340748079019221117617346524720763783330562524880879137599118753804591814958249476379965586258509958435 + (144742413163245345583217241746496697065188770646642587352823086074433499633436278474348109869044745031946303433928049585537 : Int) * 1) * (644701074723100381742698340748079019221117617346524720763783330562524880879137599118753804591814958249476379965586258509958435 : Int) = (644845817136263627088281557989825515918182806117171363351136153648599314378771035397228152701684002994508326269020186559543972 : Int) * 1 * 644701074723100381742698340748079019221117617346524720763783330562524880879137599118753804591814958249476379965586258509958435 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G009082F01LogY ^ 2) * q11EdgeS002G009082F01LogH1)) = N3.frac (644845817136263627088281557989825515918182806117171363351136153648599314378771035397228152701684002994508326269020186559543972) (644701074723100381742698340748079019221117617346524720763783330562524880879137599118753804591814958249476379965586258509958435) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (644701074723100381742698340748079019221117617346524720763783330562524880879137599118753804591814958249476379965586258509958435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (644701074723100381742698340748079019221117617346524720763783330562524880879137599118753804591814958249476379965586258509958435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (644845817136263627088281557989825515918182806117171363351136153648599314378771035397228152701684002994508326269020186559543972 : Int) * 644701074723100381742698340748079019221117617346524720763783330562524880879137599118753804591814958249476379965586258509958435 = (644845817136263627088281557989825515918182806117171363351136153648599314378771035397228152701684002994508326269020186559543972 : Int) * 644701074723100381742698340748079019221117617346524720763783330562524880879137599118753804591814958249476379965586258509958435 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G009082F01LogY ^ 2) * q11EdgeS002G009082F01LogH1)) = q11EdgeS002G009082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082F01LogY ^ 2) 0 5 q11EdgeS002G009082F01LogH1 q11EdgeS002G009082F01LogH0 q11EdgeS002G009082F01LogH1_exact hBridge32
theorem q11EdgeS002G009082F01LogP0_exact : (q11EdgeS002G009082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G009082F01LogP0 := by
  have hBridge1 : q11EdgeS002G009082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G009082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G009082F01LogP1_exact : (q11EdgeS002G009082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G009082F01LogP1 := by
  have hBridge1 : q11EdgeS002G009082F01LogP1 = N3.frac (3093091393840590632281) (4594196515447112254895449) := rfl
  have hBridge2 : q11EdgeS002G009082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G009082F01LogY = N3.frac (-55615567909) (2143407687643) := rfl
  have hInt4 : (2143407687643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2143407687643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4594196515447112254895449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-55615567909 : Int) * (-55615567909 : Int) * (4594196515447112254895449 : Int) = (3093091393840590632281 : Int) * 2143407687643 * 2143407687643 := rfl
  have hBridge8 : (q11EdgeS002G009082F01LogY * q11EdgeS002G009082F01LogY) = N3.frac (3093091393840590632281) (4594196515447112254895449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082F01LogY ^ 2) = (q11EdgeS002G009082F01LogY * q11EdgeS002G009082F01LogY) := pow_two q11EdgeS002G009082F01LogY
  have hBridge10 : (q11EdgeS002G009082F01LogY ^ 2) = N3.frac (3093091393840590632281) (4594196515447112254895449) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4594196515447112254895449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4594196515447112254895449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3093091393840590632281 : Int) * (4594196515447112254895449 : Int) = (3093091393840590632281 : Int) * 1 * 4594196515447112254895449 := rfl
  have hBridge15 : (q11EdgeS002G009082F01LogP0 * (q11EdgeS002G009082F01LogY ^ 2)) = N3.frac (3093091393840590632281) (4594196515447112254895449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4594196515447112254895449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4594196515447112254895449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3093091393840590632281 : Int) * 4594196515447112254895449 = (3093091393840590632281 : Int) * 4594196515447112254895449 := rfl
  have hBridge19 : (q11EdgeS002G009082F01LogP0 * (q11EdgeS002G009082F01LogY ^ 2)) = q11EdgeS002G009082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082F01LogY ^ 2) 0 q11EdgeS002G009082F01LogP0 q11EdgeS002G009082F01LogP1 q11EdgeS002G009082F01LogP0_exact hBridge19
theorem q11EdgeS002G009082F01LogP2_exact : (q11EdgeS002G009082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G009082F01LogP2 := by
  have hBridge1 : q11EdgeS002G009082F01LogP2 = N3.frac (9567214370650727749196170725944571359262961) (21106641622546388351708836338798162958265920911601) := rfl
  have hBridge2 : q11EdgeS002G009082F01LogP1 = N3.frac (3093091393840590632281) (4594196515447112254895449) := rfl
  have hBridge3 : q11EdgeS002G009082F01LogY = N3.frac (-55615567909) (2143407687643) := rfl
  have hInt4 : (2143407687643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2143407687643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4594196515447112254895449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-55615567909 : Int) * (-55615567909 : Int) * (4594196515447112254895449 : Int) = (3093091393840590632281 : Int) * 2143407687643 * 2143407687643 := rfl
  have hBridge8 : (q11EdgeS002G009082F01LogY * q11EdgeS002G009082F01LogY) = N3.frac (3093091393840590632281) (4594196515447112254895449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082F01LogY ^ 2) = (q11EdgeS002G009082F01LogY * q11EdgeS002G009082F01LogY) := pow_two q11EdgeS002G009082F01LogY
  have hBridge10 : (q11EdgeS002G009082F01LogY ^ 2) = N3.frac (3093091393840590632281) (4594196515447112254895449) := hBridge9.trans hBridge8
  have hInt11 : (4594196515447112254895449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4594196515447112254895449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21106641622546388351708836338798162958265920911601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3093091393840590632281 : Int) * (3093091393840590632281 : Int) * (21106641622546388351708836338798162958265920911601 : Int) = (9567214370650727749196170725944571359262961 : Int) * 4594196515447112254895449 * 4594196515447112254895449 := rfl
  have hBridge15 : (q11EdgeS002G009082F01LogP1 * (q11EdgeS002G009082F01LogY ^ 2)) = N3.frac (9567214370650727749196170725944571359262961) (21106641622546388351708836338798162958265920911601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21106641622546388351708836338798162958265920911601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21106641622546388351708836338798162958265920911601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9567214370650727749196170725944571359262961 : Int) * 21106641622546388351708836338798162958265920911601 = (9567214370650727749196170725944571359262961 : Int) * 21106641622546388351708836338798162958265920911601 := rfl
  have hBridge19 : (q11EdgeS002G009082F01LogP1 * (q11EdgeS002G009082F01LogY ^ 2)) = q11EdgeS002G009082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082F01LogY ^ 2) 1 q11EdgeS002G009082F01LogP1 q11EdgeS002G009082F01LogP2 q11EdgeS002G009082F01LogP1_exact hBridge19
theorem q11EdgeS002G009082F01LogP3_exact : (q11EdgeS002G009082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G009082F01LogP3 := by
  have hBridge1 : q11EdgeS002G009082F01LogP3 = N3.frac (29592268432887788587218103069087316606436345502637048993134244041) (96968059395093600920384184252171303021573864377412997323502918473026203849) := rfl
  have hBridge2 : q11EdgeS002G009082F01LogP2 = N3.frac (9567214370650727749196170725944571359262961) (21106641622546388351708836338798162958265920911601) := rfl
  have hBridge3 : q11EdgeS002G009082F01LogY = N3.frac (-55615567909) (2143407687643) := rfl
  have hInt4 : (2143407687643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2143407687643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4594196515447112254895449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-55615567909 : Int) * (-55615567909 : Int) * (4594196515447112254895449 : Int) = (3093091393840590632281 : Int) * 2143407687643 * 2143407687643 := rfl
  have hBridge8 : (q11EdgeS002G009082F01LogY * q11EdgeS002G009082F01LogY) = N3.frac (3093091393840590632281) (4594196515447112254895449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082F01LogY ^ 2) = (q11EdgeS002G009082F01LogY * q11EdgeS002G009082F01LogY) := pow_two q11EdgeS002G009082F01LogY
  have hBridge10 : (q11EdgeS002G009082F01LogY ^ 2) = N3.frac (3093091393840590632281) (4594196515447112254895449) := hBridge9.trans hBridge8
  have hInt11 : (21106641622546388351708836338798162958265920911601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4594196515447112254895449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (96968059395093600920384184252171303021573864377412997323502918473026203849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9567214370650727749196170725944571359262961 : Int) * (3093091393840590632281 : Int) * (96968059395093600920384184252171303021573864377412997323502918473026203849 : Int) = (29592268432887788587218103069087316606436345502637048993134244041 : Int) * 21106641622546388351708836338798162958265920911601 * 4594196515447112254895449 := rfl
  have hBridge15 : (q11EdgeS002G009082F01LogP2 * (q11EdgeS002G009082F01LogY ^ 2)) = N3.frac (29592268432887788587218103069087316606436345502637048993134244041) (96968059395093600920384184252171303021573864377412997323502918473026203849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (96968059395093600920384184252171303021573864377412997323502918473026203849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (96968059395093600920384184252171303021573864377412997323502918473026203849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29592268432887788587218103069087316606436345502637048993134244041 : Int) * 96968059395093600920384184252171303021573864377412997323502918473026203849 = (29592268432887788587218103069087316606436345502637048993134244041 : Int) * 96968059395093600920384184252171303021573864377412997323502918473026203849 := rfl
  have hBridge19 : (q11EdgeS002G009082F01LogP2 * (q11EdgeS002G009082F01LogY ^ 2)) = q11EdgeS002G009082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082F01LogY ^ 2) 2 q11EdgeS002G009082F01LogP2 q11EdgeS002G009082F01LogP3 q11EdgeS002G009082F01LogP2_exact hBridge19
theorem q11EdgeS002G009082F01LogP4_exact : (q11EdgeS002G009082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G009082F01LogP4 := by
  have hBridge1 : q11EdgeS002G009082F01LogP4 = N3.frac (91531590813985800646558167640034384334527762768382873943823494102773327739337146487521) (445490320582607637136205940018209898542220330630308879267982162846203555321141735282742706856383201) := rfl
  have hBridge2 : q11EdgeS002G009082F01LogP3 = N3.frac (29592268432887788587218103069087316606436345502637048993134244041) (96968059395093600920384184252171303021573864377412997323502918473026203849) := rfl
  have hBridge3 : q11EdgeS002G009082F01LogY = N3.frac (-55615567909) (2143407687643) := rfl
  have hInt4 : (2143407687643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2143407687643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4594196515447112254895449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-55615567909 : Int) * (-55615567909 : Int) * (4594196515447112254895449 : Int) = (3093091393840590632281 : Int) * 2143407687643 * 2143407687643 := rfl
  have hBridge8 : (q11EdgeS002G009082F01LogY * q11EdgeS002G009082F01LogY) = N3.frac (3093091393840590632281) (4594196515447112254895449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082F01LogY ^ 2) = (q11EdgeS002G009082F01LogY * q11EdgeS002G009082F01LogY) := pow_two q11EdgeS002G009082F01LogY
  have hBridge10 : (q11EdgeS002G009082F01LogY ^ 2) = N3.frac (3093091393840590632281) (4594196515447112254895449) := hBridge9.trans hBridge8
  have hInt11 : (96968059395093600920384184252171303021573864377412997323502918473026203849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4594196515447112254895449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (445490320582607637136205940018209898542220330630308879267982162846203555321141735282742706856383201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29592268432887788587218103069087316606436345502637048993134244041 : Int) * (3093091393840590632281 : Int) * (445490320582607637136205940018209898542220330630308879267982162846203555321141735282742706856383201 : Int) = (91531590813985800646558167640034384334527762768382873943823494102773327739337146487521 : Int) * 96968059395093600920384184252171303021573864377412997323502918473026203849 * 4594196515447112254895449 := rfl
  have hBridge15 : (q11EdgeS002G009082F01LogP3 * (q11EdgeS002G009082F01LogY ^ 2)) = N3.frac (91531590813985800646558167640034384334527762768382873943823494102773327739337146487521) (445490320582607637136205940018209898542220330630308879267982162846203555321141735282742706856383201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (445490320582607637136205940018209898542220330630308879267982162846203555321141735282742706856383201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (445490320582607637136205940018209898542220330630308879267982162846203555321141735282742706856383201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (91531590813985800646558167640034384334527762768382873943823494102773327739337146487521 : Int) * 445490320582607637136205940018209898542220330630308879267982162846203555321141735282742706856383201 = (91531590813985800646558167640034384334527762768382873943823494102773327739337146487521 : Int) * 445490320582607637136205940018209898542220330630308879267982162846203555321141735282742706856383201 := rfl
  have hBridge19 : (q11EdgeS002G009082F01LogP3 * (q11EdgeS002G009082F01LogY ^ 2)) = q11EdgeS002G009082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082F01LogY ^ 2) 3 q11EdgeS002G009082F01LogP3 q11EdgeS002G009082F01LogP4 q11EdgeS002G009082F01LogP3_exact hBridge19
theorem q11EdgeS002G009082F01LogP5_exact : (q11EdgeS002G009082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G009082F01LogP5 := by
  have hBridge1 : q11EdgeS002G009082F01LogP5 = N3.frac (283115575811277941800096999024487825152163152474772173449267746084804948443024781685763235328528595666265401) (2046670078486032957913328065866917521336881324909602288138994700198491685330595552757948586005761772220559936398686534952249) := rfl
  have hBridge2 : q11EdgeS002G009082F01LogP4 = N3.frac (91531590813985800646558167640034384334527762768382873943823494102773327739337146487521) (445490320582607637136205940018209898542220330630308879267982162846203555321141735282742706856383201) := rfl
  have hBridge3 : q11EdgeS002G009082F01LogY = N3.frac (-55615567909) (2143407687643) := rfl
  have hInt4 : (2143407687643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2143407687643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4594196515447112254895449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-55615567909 : Int) * (-55615567909 : Int) * (4594196515447112254895449 : Int) = (3093091393840590632281 : Int) * 2143407687643 * 2143407687643 := rfl
  have hBridge8 : (q11EdgeS002G009082F01LogY * q11EdgeS002G009082F01LogY) = N3.frac (3093091393840590632281) (4594196515447112254895449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082F01LogY ^ 2) = (q11EdgeS002G009082F01LogY * q11EdgeS002G009082F01LogY) := pow_two q11EdgeS002G009082F01LogY
  have hBridge10 : (q11EdgeS002G009082F01LogY ^ 2) = N3.frac (3093091393840590632281) (4594196515447112254895449) := hBridge9.trans hBridge8
  have hInt11 : (445490320582607637136205940018209898542220330630308879267982162846203555321141735282742706856383201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4594196515447112254895449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2046670078486032957913328065866917521336881324909602288138994700198491685330595552757948586005761772220559936398686534952249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91531590813985800646558167640034384334527762768382873943823494102773327739337146487521 : Int) * (3093091393840590632281 : Int) * (2046670078486032957913328065866917521336881324909602288138994700198491685330595552757948586005761772220559936398686534952249 : Int) = (283115575811277941800096999024487825152163152474772173449267746084804948443024781685763235328528595666265401 : Int) * 445490320582607637136205940018209898542220330630308879267982162846203555321141735282742706856383201 * 4594196515447112254895449 := rfl
  have hBridge15 : (q11EdgeS002G009082F01LogP4 * (q11EdgeS002G009082F01LogY ^ 2)) = N3.frac (283115575811277941800096999024487825152163152474772173449267746084804948443024781685763235328528595666265401) (2046670078486032957913328065866917521336881324909602288138994700198491685330595552757948586005761772220559936398686534952249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2046670078486032957913328065866917521336881324909602288138994700198491685330595552757948586005761772220559936398686534952249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2046670078486032957913328065866917521336881324909602288138994700198491685330595552757948586005761772220559936398686534952249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (283115575811277941800096999024487825152163152474772173449267746084804948443024781685763235328528595666265401 : Int) * 2046670078486032957913328065866917521336881324909602288138994700198491685330595552757948586005761772220559936398686534952249 = (283115575811277941800096999024487825152163152474772173449267746084804948443024781685763235328528595666265401 : Int) * 2046670078486032957913328065866917521336881324909602288138994700198491685330595552757948586005761772220559936398686534952249 := rfl
  have hBridge19 : (q11EdgeS002G009082F01LogP4 * (q11EdgeS002G009082F01LogY ^ 2)) = q11EdgeS002G009082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082F01LogY ^ 2) 4 q11EdgeS002G009082F01LogP4 q11EdgeS002G009082F01LogP5 q11EdgeS002G009082F01LogP4_exact hBridge19
theorem q11EdgeS002G009082F01LogP6_exact : (q11EdgeS002G009082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G009082F01LogP6 := by
  have hBridge1 : q11EdgeS002G009082F01LogP6 = N3.frac (875702351004087094992436468876144543928569623398307858705472138748564209470814656976218101571893033650574661275288622888544009681) (9402804542850400365239489250698637904620087984117769052278622958057742154013875241481526526270427269682621577506309840933489600982452291795702414801) := rfl
  have hBridge2 : q11EdgeS002G009082F01LogP5 = N3.frac (283115575811277941800096999024487825152163152474772173449267746084804948443024781685763235328528595666265401) (2046670078486032957913328065866917521336881324909602288138994700198491685330595552757948586005761772220559936398686534952249) := rfl
  have hBridge3 : q11EdgeS002G009082F01LogY = N3.frac (-55615567909) (2143407687643) := rfl
  have hInt4 : (2143407687643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2143407687643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4594196515447112254895449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-55615567909 : Int) * (-55615567909 : Int) * (4594196515447112254895449 : Int) = (3093091393840590632281 : Int) * 2143407687643 * 2143407687643 := rfl
  have hBridge8 : (q11EdgeS002G009082F01LogY * q11EdgeS002G009082F01LogY) = N3.frac (3093091393840590632281) (4594196515447112254895449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082F01LogY ^ 2) = (q11EdgeS002G009082F01LogY * q11EdgeS002G009082F01LogY) := pow_two q11EdgeS002G009082F01LogY
  have hBridge10 : (q11EdgeS002G009082F01LogY ^ 2) = N3.frac (3093091393840590632281) (4594196515447112254895449) := hBridge9.trans hBridge8
  have hInt11 : (2046670078486032957913328065866917521336881324909602288138994700198491685330595552757948586005761772220559936398686534952249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4594196515447112254895449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9402804542850400365239489250698637904620087984117769052278622958057742154013875241481526526270427269682621577506309840933489600982452291795702414801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (283115575811277941800096999024487825152163152474772173449267746084804948443024781685763235328528595666265401 : Int) * (3093091393840590632281 : Int) * (9402804542850400365239489250698637904620087984117769052278622958057742154013875241481526526270427269682621577506309840933489600982452291795702414801 : Int) = (875702351004087094992436468876144543928569623398307858705472138748564209470814656976218101571893033650574661275288622888544009681 : Int) * 2046670078486032957913328065866917521336881324909602288138994700198491685330595552757948586005761772220559936398686534952249 * 4594196515447112254895449 := rfl
  have hBridge15 : (q11EdgeS002G009082F01LogP5 * (q11EdgeS002G009082F01LogY ^ 2)) = N3.frac (875702351004087094992436468876144543928569623398307858705472138748564209470814656976218101571893033650574661275288622888544009681) (9402804542850400365239489250698637904620087984117769052278622958057742154013875241481526526270427269682621577506309840933489600982452291795702414801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9402804542850400365239489250698637904620087984117769052278622958057742154013875241481526526270427269682621577506309840933489600982452291795702414801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9402804542850400365239489250698637904620087984117769052278622958057742154013875241481526526270427269682621577506309840933489600982452291795702414801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (875702351004087094992436468876144543928569623398307858705472138748564209470814656976218101571893033650574661275288622888544009681 : Int) * 9402804542850400365239489250698637904620087984117769052278622958057742154013875241481526526270427269682621577506309840933489600982452291795702414801 = (875702351004087094992436468876144543928569623398307858705472138748564209470814656976218101571893033650574661275288622888544009681 : Int) * 9402804542850400365239489250698637904620087984117769052278622958057742154013875241481526526270427269682621577506309840933489600982452291795702414801 := rfl
  have hBridge19 : (q11EdgeS002G009082F01LogP5 * (q11EdgeS002G009082F01LogY ^ 2)) = q11EdgeS002G009082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082F01LogY ^ 2) 5 q11EdgeS002G009082F01LogP5 q11EdgeS002G009082F01LogP6 q11EdgeS002G009082F01LogP5_exact hBridge19
def q11EdgeS002G009082F01LogPositive : QI := ⟨((2991422089053 : Rat) / 1099511627776), ((2991422089055 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G009082F01LogPositive_exact : logPos q11EdgeS002G009082F01LogArgument q11EdgeS002G009082F01LogK = q11EdgeS002G009082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G009082F01LogArgument q11EdgeS002G009082F01LogK q11EdgeS002G009082F01LogDown q11EdgeS002G009082F01LogUp q11EdgeS002G009082F01LogY q11EdgeS002G009082F01LogH0 q11EdgeS002G009082F01LogP6 q11EdgeS002G009082F01LogPositive
    q11EdgeS002G009082F01LogDown_exact q11EdgeS002G009082F01LogUp_exact q11EdgeS002G009082F01LogY_exact q11EdgeS002G009082F01LogH0_exact q11EdgeS002G009082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082F01LogDown = N3.frac (1043896059867) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G009082F01LogUp = N3.frac (260974014967) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G009082F01LogY = N3.frac (-55615567909) (2143407687643) := rfl
  have hBridge7 : q11EdgeS002G009082F01LogH0 = N3.frac (644845817136263627088281557989825515918182806117171363351136153648599314378771035397228152701684002994508326269020186559543972) (644701074723100381742698340748079019221117617346524720763783330562524880879137599118753804591814958249476379965586258509958435) := rfl
  have hBridge8 : q11EdgeS002G009082F01LogP6 = N3.frac (875702351004087094992436468876144543928569623398307858705472138748564209470814656976218101571893033650574661275288622888544009681) (9402804542850400365239489250698637904620087984117769052278622958057742154013875241481526526270427269682621577506309840933489600982452291795702414801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1043896059867 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1043896059866 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G009082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2143407687643 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2143407687642 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-55615567909 : Int) * 1 < (0 : Int) * 2143407687643 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55615567908 rfl
  have hBridge16 : q11EdgeS002G009082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G009082F01LogY) = N3.frac (55615567909) (2143407687643) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-55615567909) (2143407687643))
  have hInt18 : (2143407687643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (644701074723100381742698340748079019221117617346524720763783330562524880879137599118753804591814958249476379965586258509958435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1381857239793197545746887625142132933382979063110844257174437097381290545356806346287146806855950775146048754697583694269686039851393118705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-55615567909 : Int) * (644845817136263627088281557989825515918182806117171363351136153648599314378771035397228152701684002994508326269020186559543972 : Int) * (1381857239793197545746887625142132933382979063110844257174437097381290545356806346287146806855950775146048754697583694269686039851393118705 : Int) = (-35863466333776465658854974926495462511608656341485724569445226565548733291563380667096785116947128487200037173680620788494166846837594548 : Int) * 2143407687643 * 644701074723100381742698340748079019221117617346524720763783330562524880879137599118753804591814958249476379965586258509958435 := rfl
  have hBridge22 : (q11EdgeS002G009082F01LogY * q11EdgeS002G009082F01LogH0) = N3.frac (-35863466333776465658854974926495462511608656341485724569445226565548733291563380667096785116947128487200037173680620788494166846837594548) (1381857239793197545746887625142132933382979063110844257174437097381290545356806346287146806855950775146048754697583694269686039851393118705) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1381857239793197545746887625142132933382979063110844257174437097381290545356806346287146806855950775146048754697583694269686039851393118705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1381857239793197545746887625142132933382979063110844257174437097381290545356806346287146806855950775146048754697583694269686039851393118705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-35863466333776465658854974926495462511608656341485724569445226565548733291563380667096785116947128487200037173680620788494166846837594548 : Int) * (1381857239793197545746887625142132933382979063110844257174437097381290545356806346287146806855950775146048754697583694269686039851393118705 : Int) = (-71726932667552931317709949852990925023217312682971449138890453131097466583126761334193570233894256974400074347361241576988333693675189096 : Int) * 1 * 1381857239793197545746887625142132933382979063110844257174437097381290545356806346287146806855950775146048754697583694269686039851393118705 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G009082F01LogY * q11EdgeS002G009082F01LogH0)) = N3.frac (-71726932667552931317709949852990925023217312682971449138890453131097466583126761334193570233894256974400074347361241576988333693675189096) (1381857239793197545746887625142132933382979063110844257174437097381290545356806346287146806855950775146048754697583694269686039851393118705) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2143407687643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9402804542850400365239489250698637904620087984117769052278622958057742154013875241481526526270427269682621577506309840933489600982452291795702414801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20154043542550072354934736290750322193391493572445076673732430814690797684808406302281407005175062807004037873945016478397146094200584807777392413073562628004043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55615567909 : Int) * (875702351004087094992436468876144543928569623398307858705472138748564209470814656976218101571893033650574661275288622888544009681 : Int) * (20154043542550072354934736290750322193391493572445076673732430814690797684808406302281407005175062807004037873945016478397146094200584807777392413073562628004043 : Int) = (48702683570338760168102384276149381792959197535343146071522562562478243068070993508613398425966676658677557251030486949832911108548808927029 : Int) * 2143407687643 * 9402804542850400365239489250698637904620087984117769052278622958057742154013875241481526526270427269682621577506309840933489600982452291795702414801 := rfl
  have hBridge32 : ((-q11EdgeS002G009082F01LogY) * q11EdgeS002G009082F01LogP6) = N3.frac (48702683570338760168102384276149381792959197535343146071522562562478243068070993508613398425966676658677557251030486949832911108548808927029) (20154043542550072354934736290750322193391493572445076673732430814690797684808406302281407005175062807004037873945016478397146094200584807777392413073562628004043) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2143407687643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2143407687643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4594196515447112254895449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-55615567909 : Int) * (-55615567909 : Int) * (4594196515447112254895449 : Int) = (3093091393840590632281 : Int) * 2143407687643 * 2143407687643 := rfl
  have hBridge37 : (q11EdgeS002G009082F01LogY * q11EdgeS002G009082F01LogY) = N3.frac (3093091393840590632281) (4594196515447112254895449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G009082F01LogY ^ 2) = (q11EdgeS002G009082F01LogY * q11EdgeS002G009082F01LogY) := pow_two q11EdgeS002G009082F01LogY
  have hBridge39 : (q11EdgeS002G009082F01LogY ^ 2) = N3.frac (3093091393840590632281) (4594196515447112254895449) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4594196515447112254895449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4594196515447112254895449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4594196515447112254895449 - (3093091393840590632281 : Int) * 1) * (4594196515447112254895449 : Int) = (4591103424053271664263168 : Int) * 1 * 4594196515447112254895449 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G009082F01LogY ^ 2)) = N3.frac (4591103424053271664263168) (4594196515447112254895449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (20154043542550072354934736290750322193391493572445076673732430814690797684808406302281407005175062807004037873945016478397146094200584807777392413073562628004043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4594196515447112254895449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (20140474619578895679761344978913727096664144953563258553733023006873477207109125619067026698983996264449769824519997768475010208939677918128833986689448569470976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4591103424053271664263168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (48702683570338760168102384276149381792959197535343146071522562562478243068070993508613398425966676658677557251030486949832911108548808927029 : Int) * 4594196515447112254895449 * (20140474619578895679761344978913727096664144953563258553733023006873477207109125619067026698983996264449769824519997768475010208939677918128833986689448569470976 : Int) = (48702683570338760168102384276149381792959197535343146071522562562478243068070993508613398425966676658677557251030486949832911108548808927029 : Int) * 20154043542550072354934736290750322193391493572445076673732430814690797684808406302281407005175062807004037873945016478397146094200584807777392413073562628004043 * (4591103424053271664263168 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G009082F01LogY) * q11EdgeS002G009082F01LogP6) / ((1 : Rat) - (q11EdgeS002G009082F01LogY ^ 2))) = N3.frac (48702683570338760168102384276149381792959197535343146071522562562478243068070993508613398425966676658677557251030486949832911108548808927029) (20140474619578895679761344978913727096664144953563258553733023006873477207109125619067026698983996264449769824519997768475010208939677918128833986689448569470976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20140474619578895679761344978913727096664144953563258553733023006873477207109125619067026698983996264449769824519997768475010208939677918128833986689448569470976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (10070237309789447839880672489456863548332072476781629276866511503436738603554562809533513349491998132224884912259998884237505104469838959064416993344724284735488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (48702683570338760168102384276149381792959197535343146071522562562478243068070993508613398425966676658677557251030486949832911108548808927029 : Int) * (10070237309789447839880672489456863548332072476781629276866511503436738603554562809533513349491998132224884912259998884237505104469838959064416993344724284735488 : Int) = (48702683570338760168102384276149381792959197535343146071522562562478243068070993508613398425966676658677557251030486949832911108548808927029 : Int) * 1 * 20140474619578895679761344978913727096664144953563258553733023006873477207109125619067026698983996264449769824519997768475010208939677918128833986689448569470976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G009082F01LogY) * q11EdgeS002G009082F01LogP6) / ((1 : Rat) - (q11EdgeS002G009082F01LogY ^ 2)))) = N3.frac (48702683570338760168102384276149381792959197535343146071522562562478243068070993508613398425966676658677557251030486949832911108548808927029) (10070237309789447839880672489456863548332072476781629276866511503436738603554562809533513349491998132224884912259998884237505104469838959064416993344724284735488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS002G009082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS002G009082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G009082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G009082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((260974014967 : Int) * 1099511627776 - (1043896059867 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G009082F01LogUp - q11EdgeS002G009082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1043896059867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1043896059867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1043896059867 : Int) = (1 : Int) * 1099511627776 * (1043896059867 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G009082F01LogUp - q11EdgeS002G009082F01LogDown) / q11EdgeS002G009082F01LogDown) = N3.frac (1) (1043896059867) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1381857239793197545746887625142132933382979063110844257174437097381290545356806346287146806855950775146048754697583694269686039851393118705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (10070237309789447839880672489456863548332072476781629276866511503436738603554562809533513349491998132224884912259998884237505104469838959064416993344724284735488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1057374917527892023187470611392970672574867610062071074070983707860857553373229095001018901696659803883612915787299882844938035969333090701763784301196049897226240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-71726932667552931317709949852990925023217312682971449138890453131097466583126761334193570233894256974400074347361241576988333693675189096 : Int) * 10070237309789447839880672489456863548332072476781629276866511503436738603554562809533513349491998132224884912259998884237505104469838959064416993344724284735488 - (48702683570338760168102384276149381792959197535343146071522562562478243068070993508613398425966676658677557251030486949832911108548808927029 : Int) * 1381857239793197545746887625142132933382979063110844257174437097381290545356806346287146806855950775146048754697583694269686039851393118705) * (1057374917527892023187470611392970672574867610062071074070983707860857553373229095001018901696659803883612915787299882844938035969333090701763784301196049897226240 : Int) = (-54884294361140121630058401688979173824661543314106816300351058780438595601928193993746736116242130845131328741794524840935954268499075074778334683756906255340733 : Int) * 1381857239793197545746887625142132933382979063110844257174437097381290545356806346287146806855950775146048754697583694269686039851393118705 * 10070237309789447839880672489456863548332072476781629276866511503436738603554562809533513349491998132224884912259998884237505104469838959064416993344724284735488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G009082F01LogY * q11EdgeS002G009082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G009082F01LogY) * q11EdgeS002G009082F01LogP6) / ((1 : Rat) - (q11EdgeS002G009082F01LogY ^ 2))))) = N3.frac (-54884294361140121630058401688979173824661543314106816300351058780438595601928193993746736116242130845131328741794524840935954268499075074778334683756906255340733) (1057374917527892023187470611392970672574867610062071074070983707860857553373229095001018901696659803883612915787299882844938035969333090701763784301196049897226240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G009082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1057374917527892023187470611392970672574867610062071074070983707860857553373229095001018901696659803883612915787299882844938035969333090701763784301196049897226240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (100839130165852739638087330951020304925429116255004031569574709688268428170512113094427004022279720676766673639993656429761699292119320936371210508460621824000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-54884294361140121630058401688979173824661543314106816300351058780438595601928193993746736116242130845131328741794524840935954268499075074778334683756906255340733 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 1057374917527892023187470611392970672574867610062071074070983707860857553373229095001018901696659803883612915787299882844938035969333090701763784301196049897226240) * (100839130165852739638087330951020304925429116255004031569574709688268428170512113094427004022279720676766673639993656429761699292119320936371210508460621824000000000000000000000 : Int) = (274351260867682656163904426898629406034789491879683809620210038139766729248651506081392678258304154438323283678089879907395319136937602354033545471076634947870080608705031588307 : Int) * 1057374917527892023187470611392970672574867610062071074070983707860857553373229095001018901696659803883612915787299882844938035969333090701763784301196049897226240 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G009082F01LogY * q11EdgeS002G009082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G009082F01LogY) * q11EdgeS002G009082F01LogP6) / ((1 : Rat) - (q11EdgeS002G009082F01LogY ^ 2))))) + ((q11EdgeS002G009082F01LogK : Rat) * L2.lo)) = N3.frac (274351260867682656163904426898629406034789491879683809620210038139766729248651506081392678258304154438323283678089879907395319136937602354033545471076634947870080608705031588307) (100839130165852739638087330951020304925429116255004031569574709688268428170512113094427004022279720676766673639993656429761699292119320936371210508460621824000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1381857239793197545746887625142132933382979063110844257174437097381290545356806346287146806855950775146048754697583694269686039851393118705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (10070237309789447839880672489456863548332072476781629276866511503436738603554562809533513349491998132224884912259998884237505104469838959064416993344724284735488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1057374917527892023187470611392970672574867610062071074070983707860857553373229095001018901696659803883612915787299882844938035969333090701763784301196049897226240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-71726932667552931317709949852990925023217312682971449138890453131097466583126761334193570233894256974400074347361241576988333693675189096 : Int) * 10070237309789447839880672489456863548332072476781629276866511503436738603554562809533513349491998132224884912259998884237505104469838959064416993344724284735488 + (48702683570338760168102384276149381792959197535343146071522562562478243068070993508613398425966676658677557251030486949832911108548808927029 : Int) * 1381857239793197545746887625142132933382979063110844257174437097381290545356806346287146806855950775146048754697583694269686039851393118705) * (1057374917527892023187470611392970672574867610062071074070983707860857553373229095001018901696659803883612915787299882844938035969333090701763784301196049897226240 : Int) = (-54884294361140121619830838139208034189360042616115446123829627298016534926908455855626305071947222208322515072341522742613667245782672815313423350961656380664643 : Int) * 1381857239793197545746887625142132933382979063110844257174437097381290545356806346287146806855950775146048754697583694269686039851393118705 * 10070237309789447839880672489456863548332072476781629276866511503436738603554562809533513349491998132224884912259998884237505104469838959064416993344724284735488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G009082F01LogY * q11EdgeS002G009082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G009082F01LogY) * q11EdgeS002G009082F01LogP6) / ((1 : Rat) - (q11EdgeS002G009082F01LogY ^ 2))))) = N3.frac (-54884294361140121619830838139208034189360042616115446123829627298016534926908455855626305071947222208322515072341522742613667245782672815313423350961656380664643) (1057374917527892023187470611392970672574867610062071074070983707860857553373229095001018901696659803883612915787299882844938035969333090701763784301196049897226240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1057374917527892023187470611392970672574867610062071074070983707860857553373229095001018901696659803883612915787299882844938035969333090701763784301196049897226240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1043896059867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1057374917527892023187470611392970672574867610062071074070983707860857553373229095001018901696659803883612915787299882844938035969333090701763784301196049897226240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-54884294361140121619830838139208034189360042616115446123829627298016534926908455855626305071947222208322515072341522742613667245782672815313423350961656380664643 : Int) * 1043896059867 + (1 : Int) * 1057374917527892023187470611392970672574867610062071074070983707860857553373229095001018901696659803883612915787299882844938035969333090701763784301196049897226240) * (1057374917527892023187470611392970672574867610062071074070983707860857553373229095001018901696659803883612915787299882844938035969333090701763784301196049897226240 : Int) = (-54884294360127209551111458809117308430422857626152448070434206095667543660696306925991064468929230261980603663319548722338868596249034134507111048902576551897923 : Int) * 1057374917527892023187470611392970672574867610062071074070983707860857553373229095001018901696659803883612915787299882844938035969333090701763784301196049897226240 * 1043896059867 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G009082F01LogY * q11EdgeS002G009082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G009082F01LogY) * q11EdgeS002G009082F01LogP6) / ((1 : Rat) - (q11EdgeS002G009082F01LogY ^ 2))))) + ((q11EdgeS002G009082F01LogUp - q11EdgeS002G009082F01LogDown) / q11EdgeS002G009082F01LogDown)) = N3.frac (-54884294360127209551111458809117308430422857626152448070434206095667543660696306925991064468929230261980603663319548722338868596249034134507111048902576551897923) (1057374917527892023187470611392970672574867610062071074070983707860857553373229095001018901696659803883612915787299882844938035969333090701763784301196049897226240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G009082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1057374917527892023187470611392970672574867610062071074070983707860857553373229095001018901696659803883612915787299882844938035969333090701763784301196049897226240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (100839130165852739638087330951020304925429116255004031569574709688268428170512113094427004022279720676766673639993656429761699292119320936371210508460621824000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-54884294360127209551111458809117308430422857626152448070434206095667543660696306925991064468929230261980603663319548722338868596249034134507111048902576551897923 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 1057374917527892023187470611392970672574867610062071074070983707860857553373229095001018901696659803883612915787299882844938035969333090701763784301196049897226240) * (100839130165852739638087330951020304925429116255004031569574709688268428170512113094427004022279720676766673639993656429761699292119320936371210508460621824000000000000000000000 : Int) = (274351260867779254987754719347624370013269694376548724602072709336229297172914108114931410964450949421534305166781363913717372792123229382656265786888904355738453062128034231853 : Int) * 1057374917527892023187470611392970672574867610062071074070983707860857553373229095001018901696659803883612915787299882844938035969333090701763784301196049897226240 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G009082F01LogY * q11EdgeS002G009082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G009082F01LogY) * q11EdgeS002G009082F01LogP6) / ((1 : Rat) - (q11EdgeS002G009082F01LogY ^ 2))))) + ((q11EdgeS002G009082F01LogUp - q11EdgeS002G009082F01LogDown) / q11EdgeS002G009082F01LogDown)) + ((q11EdgeS002G009082F01LogK : Rat) * L2.hi)) = N3.frac (274351260867779254987754719347624370013269694376548724602072709336229297172914108114931410964450949421534305166781363913717372792123229382656265786888904355738453062128034231853) (100839130165852739638087330951020304925429116255004031569574709688268428170512113094427004022279720676766673639993656429761699292119320936371210508460621824000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (100839130165852739638087330951020304925429116255004031569574709688268428170512113094427004022279720676766673639993656429761699292119320936371210508460621824000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2991422089053 : Int) * 100839130165852739638087330951020304925429116255004031569574709688268428170512113094427004022279720676766673639993656429761699292119320936371210508460621824000000000000000000000 ≤ (274351260867682656163904426898629406034789491879683809620210038139766729248651506081392678258304154438323283678089879907395319136937602354033545471076634947870080608705031588307 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1174658447373556250271790843199572115319476915686811634019669054266658733802192492209653373446811418324876626895425178496276802706391906283950835677941573602197100928258015232 rfl
  have hInt115 : (274351260867682656163904426898629406034789491879683809620210038139766729248651506081392678258304154438323283678089879907395319136937602354033545471076634947870080608705031588307 : Int) * 1099511627776 < ((2991422089053 : Int)+1) * 100839130165852739638087330951020304925429116255004031569574709688268428170512113094427004022279720676766673639993656429761699292119320936371210508460621824000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99664471718479183387815540107820732810109639339317219935555040634001769436709920602217350648832909258441797013098231251265422489412929030087259672782680250397802899071741984767 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G009082F01LogY * q11EdgeS002G009082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G009082F01LogY) * q11EdgeS002G009082F01LogP6) / ((1 : Rat) - (q11EdgeS002G009082F01LogY ^ 2))))) + ((q11EdgeS002G009082F01LogK : Rat) * L2.lo))) = N3.frac (2991422089053) 1099511627776 := root129_rdn_cert (2991422089053 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (100839130165852739638087330951020304925429116255004031569574709688268428170512113094427004022279720676766673639993656429761699292119320936371210508460621824000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2991422089055 : Int)-1) * 100839130165852739638087330951020304925429116255004031569574709688268428170512113094427004022279720676766673639993656429761699292119320936371210508460621824000000000000000000000 < (274351260867779254987754719347624370013269694376548724602072709336229297172914108114931410964450949421534305166781363913717372792123229382656265786888904355738453062128034231853 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6547058334402958940278759097431749107932569152357903778472510824937276940749822677414682146867919076446559047132858049093975190776428785845868605219178360566576787741818748927 rfl
  have hInt119 : (274351260867779254987754719347624370013269694376548724602072709336229297172914108114931410964450949421534305166781363913717372792123229382656265786888904355738453062128034231853 : Int) * 1099511627776 ≤ (2991422089055 : Int) * 100839130165852739638087330951020304925429116255004031569574709688268428170512113094427004022279720676766673639993656429761699292119320936371210508460621824000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 94292071831449780697808571853588555817496547102646127791102198863331151229762290417012321875411801600320114592860798380667724101342892150525341903241443463433423212258181251072 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G009082F01LogY * q11EdgeS002G009082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G009082F01LogY) * q11EdgeS002G009082F01LogP6) / ((1 : Rat) - (q11EdgeS002G009082F01LogY ^ 2))))) + ((q11EdgeS002G009082F01LogUp - q11EdgeS002G009082F01LogDown) / q11EdgeS002G009082F01LogDown)) + ((q11EdgeS002G009082F01LogK : Rat) * L2.hi))) = N3.frac (2991422089055) 1099511627776 := root129_rup_cert (2991422089055 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G009082F01LogPositive.lo = N3.frac (2991422089053) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G009082F01LogPositive.hi = N3.frac (2991422089055) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2991422089053 : Int) * 1099511627776 = (2991422089053 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G009082F01LogY * q11EdgeS002G009082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G009082F01LogY) * q11EdgeS002G009082F01LogP6) / ((1 : Rat) - (q11EdgeS002G009082F01LogY ^ 2))))) + ((q11EdgeS002G009082F01LogK : Rat) * L2.lo))) = q11EdgeS002G009082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2991422089055 : Int) * 1099511627776 = (2991422089055 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G009082F01LogY * q11EdgeS002G009082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G009082F01LogY) * q11EdgeS002G009082F01LogP6) / ((1 : Rat) - (q11EdgeS002G009082F01LogY ^ 2))))) + ((q11EdgeS002G009082F01LogUp - q11EdgeS002G009082F01LogDown) / q11EdgeS002G009082F01LogDown)) + ((q11EdgeS002G009082F01LogK : Rat) * L2.hi))) = q11EdgeS002G009082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G009082F01LogValue : QI := ⟨((2991422089053 : Rat) / 1099511627776), ((2991422089055 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G009082F01LogValue_exact : logI q11EdgeS002G009082F01LogArgument = q11EdgeS002G009082F01LogValue := by
  refine q11LogI082_exact q11EdgeS002G009082F01LogArgument q11EdgeS002G009082F01LogK q11EdgeS002G009082F01LogPositive q11EdgeS002G009082F01LogValue q11EdgeS002G009082F01LogK_exact q11EdgeS002G009082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082F01LogArgument = N3.frac (1497523554178836394622249780826623486789321) (98581687391410157710469410639008025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98581687391410157710469410639008025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98581687391410157710469410639008024999999 rfl
  have hInt7 : (0 : Int) * 98581687391410157710469410639008025000000 < (1497523554178836394622249780826623486789321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1497523554178836394622249780826623486789320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G009082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G009082F01LogPositive.lo = N3.frac (2991422089053) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G009082F01LogPositive.hi = N3.frac (2991422089055) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G009082F01LogValue.lo = N3.frac (2991422089053) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G009082F01LogValue.hi = N3.frac (2991422089055) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2991422089053 : Int) * 1099511627776 = (2991422089053 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G009082F01LogPositive.lo = q11EdgeS002G009082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2991422089055 : Int) * 1099511627776 = (2991422089055 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G009082F01LogPositive.hi = q11EdgeS002G009082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G009082F01AtanMagnitude : Rat := ((4757758505413777373 : Rat) / 191446862500000000)
def q11EdgeS002G009082F01AtanReduced : Rat := ((191446862500000000 : Rat) / 4757758505413777373)
def q11EdgeS002G009082F01AtanRatio : Rat := ((191446862500000000 : Rat) / 4757758505413777373)
def q11EdgeS002G009082F01AtanDown : Rat := ((22121556945 : Rat) / 549755813888)
def q11EdgeS002G009082F01AtanUp : Rat := ((44243113891 : Rat) / 1099511627776)
def q11EdgeS002G009082F01AtanIndex : Nat := 0
theorem q11EdgeS002G009082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G009082F01AtanArgument = q11EdgeS002G009082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G009082F01AtanArgument = N3.frac (4757758505413777373) (191446862500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (191446862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 191446862499999999 rfl
  have hInt5 : (0 : Int) * 191446862500000000 ≤ (4757758505413777373 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4757758505413777373 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G009082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G009082F01AtanMagnitude = N3.frac (4757758505413777373) (191446862500000000) := rfl
  have hInt8 : (191446862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (191446862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4757758505413777373 : Int) * 191446862500000000 = (4757758505413777373 : Int) * 191446862500000000 := rfl
  have hBridge11 : q11EdgeS002G009082F01AtanArgument = q11EdgeS002G009082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G009082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G009082F01AtanMagnitude = q11EdgeS002G009082F01AtanReduced := by
  have hBridge1 : q11EdgeS002G009082F01AtanMagnitude = N3.frac (4757758505413777373) (191446862500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (191446862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 191446862499999999 rfl
  have hInt5 : (1 : Int) * 191446862500000000 < (4757758505413777373 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4566311642913777372 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G009082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (191446862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4757758505413777373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4757758505413777373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 191446862500000000 * (4757758505413777373 : Int) = (191446862500000000 : Int) * 1 * (4757758505413777373 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G009082F01AtanMagnitude) = N3.frac (191446862500000000) (4757758505413777373) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G009082F01AtanReduced = N3.frac (191446862500000000) (4757758505413777373) := rfl
  have hInt14 : (4757758505413777373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4757758505413777373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (191446862500000000 : Int) * 4757758505413777373 = (191446862500000000 : Int) * 4757758505413777373 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G009082F01AtanMagnitude) = q11EdgeS002G009082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G009082F01AtanIndex_exact : atIdx q11EdgeS002G009082F01AtanReduced = q11EdgeS002G009082F01AtanIndex := by
  have hBridge1 : q11EdgeS002G009082F01AtanReduced = N3.frac (191446862500000000) (4757758505413777373) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (4757758505413777373 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4757758505413777372 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (191446862500000000 : Int) * 8 < (1 : Int) * 4757758505413777373 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3226183605413777372 rfl
  have hBridge13 : q11EdgeS002G009082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G009082F01AtanIndex]
theorem q11EdgeS002G009082F01AtanRatio_exact : (q11EdgeS002G009082F01AtanReduced - (q11EdgeS002G009082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G009082F01AtanReduced * ((q11EdgeS002G009082F01AtanIndex : Rat) / 4)) = q11EdgeS002G009082F01AtanRatio := by
  have hBridge1 : q11EdgeS002G009082F01AtanReduced = N3.frac (191446862500000000) (4757758505413777373) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G009082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G009082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G009082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G009082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4757758505413777373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4757758505413777373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((191446862500000000 : Int) * 1 - (0 : Int) * 4757758505413777373) * (4757758505413777373 : Int) = (191446862500000000 : Int) * 4757758505413777373 * 1 := rfl
  have hBridge16 : (q11EdgeS002G009082F01AtanReduced - ((q11EdgeS002G009082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (191446862500000000) (4757758505413777373) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4757758505413777373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (191446862500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4757758505413777373 * 1 := rfl
  have hBridge22 : (q11EdgeS002G009082F01AtanReduced * ((q11EdgeS002G009082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G009082F01AtanReduced * ((q11EdgeS002G009082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4757758505413777373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4757758505413777373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (191446862500000000 : Int) * 1 * (4757758505413777373 : Int) = (191446862500000000 : Int) * 4757758505413777373 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G009082F01AtanReduced - ((q11EdgeS002G009082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G009082F01AtanReduced * ((q11EdgeS002G009082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (191446862500000000) (4757758505413777373) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G009082F01AtanRatio = N3.frac (191446862500000000) (4757758505413777373) := rfl
  have hInt35 : (4757758505413777373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4757758505413777373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (191446862500000000 : Int) * 4757758505413777373 = (191446862500000000 : Int) * 4757758505413777373 := rfl
  have hBridge38 : ((q11EdgeS002G009082F01AtanReduced - ((q11EdgeS002G009082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G009082F01AtanReduced * ((q11EdgeS002G009082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G009082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G009082F01AtanDown_exact : rdn q11EdgeS002G009082F01AtanRatio = q11EdgeS002G009082F01AtanDown := by
  have hBridge1 : q11EdgeS002G009082F01AtanRatio = N3.frac (191446862500000000) (4757758505413777373) := rfl
  have hInt2 : 0 < (4757758505413777373 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (44243113890 : Int) * 4757758505413777373 ≤ (191446862500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3845118911255989030 rfl
  have hInt4 : (191446862500000000 : Int) * 1099511627776 < ((44243113890 : Int)+1) * 4757758505413777373 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 912639594157788342 rfl
  have hBridge5 : (rdn q11EdgeS002G009082F01AtanRatio) = N3.frac (44243113890) 1099511627776 := root129_rdn_cert (44243113890 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G009082F01AtanDown = N3.frac (22121556945) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (44243113890 : Int) * 549755813888 = (22121556945 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G009082F01AtanRatio) = q11EdgeS002G009082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G009082F01AtanUp_exact : rup q11EdgeS002G009082F01AtanRatio = q11EdgeS002G009082F01AtanUp := by
  have hBridge1 : q11EdgeS002G009082F01AtanRatio = N3.frac (191446862500000000) (4757758505413777373) := rfl
  have hInt2 : 0 < (4757758505413777373 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((44243113891 : Int)-1) * 4757758505413777373 < (191446862500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3845118911255989029 rfl
  have hInt4 : (191446862500000000 : Int) * 1099511627776 ≤ (44243113891 : Int) * 4757758505413777373 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 912639594157788343 rfl
  have hBridge5 : (rup q11EdgeS002G009082F01AtanRatio) = N3.frac (44243113891) 1099511627776 := root129_rup_cert (44243113891 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G009082F01AtanUp = N3.frac (44243113891) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (44243113891 : Int) * 1099511627776 = (44243113891 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G009082F01AtanRatio) = q11EdgeS002G009082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G009082F01AtanH0 : Rat := ((194068388661824728778463167575489079269710547137590774167401743379708085166616777210260604335462638372005996716960117273 : Rat) / (77 * 2 ^ 390))
def q11EdgeS002G009082F01AtanH1 : Rat := ((641841416767837193532845540420420464960245504891069025004294533861475013688337175834790141160597 : Rat) / (231 * 2 ^ 312))
def q11EdgeS002G009082F01AtanH2 : Rat := ((2123282448846573887847905125924892384034269722166934885836632074595359293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS002G009082F01AtanH3 : Rat := ((1003518676977959450416377352391866388579247260871 : Rat) / (77 * 2 ^ 156))
def q11EdgeS002G009082F01AtanH4 : Rat := ((3320141734405192330844759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G009082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G009082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G009082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G009082F01AtanP1 : Rat := ((489363281670877733025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G009082F01AtanP2 : Rat := ((239476421447690818615989042718763175650625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G009082F01AtanP3 : Rat := ((117190967482440147605262582019104304895772881612966179424390625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G009082F01AtanP4 : Rat := ((57348956429392031113861527724065430909854603686440221426932943573871206892062890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G009082F01AtanP5 : Rat := ((28064473518687467061833386099388809302009468118524101621369230717377283539658665917662048553228525390625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G009082F01AtanP6 : Rat := ((13733722859470344067715408572858839381332184934131995795452127760870647587996924828268829402326160769415490799451152587890625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G009082F01AtanH6_exact : hsum (-q11EdgeS002G009082F01AtanDown ^ 2) 6 0 = q11EdgeS002G009082F01AtanH6 := by
  have hBridge1 : q11EdgeS002G009082F01AtanDown = N3.frac (22121556945) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22121556945 : Int) * (22121556945 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (489363281670877733025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G009082F01AtanDown * q11EdgeS002G009082F01AtanDown) = N3.frac (489363281670877733025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F01AtanDown ^ 2) = (q11EdgeS002G009082F01AtanDown * q11EdgeS002G009082F01AtanDown) := pow_two q11EdgeS002G009082F01AtanDown
  have hBridge8 : (q11EdgeS002G009082F01AtanDown ^ 2) = N3.frac (489363281670877733025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082F01AtanDown ^ 2)) = N3.frac (-489363281670877733025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (489363281670877733025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G009082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G009082F01AtanH5_exact : hsum (-q11EdgeS002G009082F01AtanDown ^ 2) 5 1 = q11EdgeS002G009082F01AtanH5 := by
  have hBridge1 : q11EdgeS002G009082F01AtanDown = N3.frac (22121556945) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22121556945 : Int) * (22121556945 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (489363281670877733025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G009082F01AtanDown * q11EdgeS002G009082F01AtanDown) = N3.frac (489363281670877733025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F01AtanDown ^ 2) = (q11EdgeS002G009082F01AtanDown * q11EdgeS002G009082F01AtanDown) := pow_two q11EdgeS002G009082F01AtanDown
  have hBridge8 : (q11EdgeS002G009082F01AtanDown ^ 2) = N3.frac (489363281670877733025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082F01AtanDown ^ 2)) = N3.frac (-489363281670877733025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (489363281670877733025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-489363281670877733025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G009082F01AtanDown ^ 2)) * q11EdgeS002G009082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G009082F01AtanDown ^ 2)) * q11EdgeS002G009082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G009082F01AtanDown ^ 2)) * q11EdgeS002G009082F01AtanH6)) = q11EdgeS002G009082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082F01AtanDown ^ 2) 5 0 q11EdgeS002G009082F01AtanH6 q11EdgeS002G009082F01AtanH5 q11EdgeS002G009082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c0a059997c951505 : q11EdgeS002G009082F01AtanH4 = N3.frac (3320141734405192330844759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G009082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082F01AtanH4_exact : hsum (-q11EdgeS002G009082F01AtanDown ^ 2) 4 2 = q11EdgeS002G009082F01AtanH4 := by
  have hBridge1 : q11EdgeS002G009082F01AtanDown = N3.frac (22121556945) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22121556945 : Int) * (22121556945 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (489363281670877733025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G009082F01AtanDown * q11EdgeS002G009082F01AtanDown) = N3.frac (489363281670877733025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F01AtanDown ^ 2) = (q11EdgeS002G009082F01AtanDown * q11EdgeS002G009082F01AtanDown) := pow_two q11EdgeS002G009082F01AtanDown
  have hBridge8 : (q11EdgeS002G009082F01AtanDown ^ 2) = N3.frac (489363281670877733025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082F01AtanDown ^ 2)) = N3.frac (-489363281670877733025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (489363281670877733025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082F01AtanH4 = N3.frac (3320141734405192330844759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c0a059997c951505
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-489363281670877733025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-489363281670877733025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G009082F01AtanDown ^ 2)) * q11EdgeS002G009082F01AtanH5) = N3.frac (-489363281670877733025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-489363281670877733025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3320141734405192330844759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G009082F01AtanDown ^ 2)) * q11EdgeS002G009082F01AtanH5)) = N3.frac (3320141734405192330844759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3320141734405192330844759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3320141734405192330844759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G009082F01AtanDown ^ 2)) * q11EdgeS002G009082F01AtanH5)) = q11EdgeS002G009082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082F01AtanDown ^ 2) 4 1 q11EdgeS002G009082F01AtanH5 q11EdgeS002G009082F01AtanH4 q11EdgeS002G009082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7edffd3439646264 : q11EdgeS002G009082F01AtanH3 = N3.frac (1003518676977959450416377352391866388579247260871) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G009082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082F01AtanH3_exact : hsum (-q11EdgeS002G009082F01AtanDown ^ 2) 3 3 = q11EdgeS002G009082F01AtanH3 := by
  have hBridge1 : q11EdgeS002G009082F01AtanDown = N3.frac (22121556945) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22121556945 : Int) * (22121556945 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (489363281670877733025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G009082F01AtanDown * q11EdgeS002G009082F01AtanDown) = N3.frac (489363281670877733025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F01AtanDown ^ 2) = (q11EdgeS002G009082F01AtanDown * q11EdgeS002G009082F01AtanDown) := pow_two q11EdgeS002G009082F01AtanDown
  have hBridge8 : (q11EdgeS002G009082F01AtanDown ^ 2) = N3.frac (489363281670877733025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082F01AtanDown ^ 2)) = N3.frac (-489363281670877733025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (489363281670877733025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082F01AtanH3 = N3.frac (1003518676977959450416377352391866388579247260871) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7edffd3439646264
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082F01AtanH4 = N3.frac (3320141734405192330844759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c0a059997c951505
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-489363281670877733025 : Int) * (3320141734405192330844759 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-180528383862329406950852871511169633458051775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G009082F01AtanDown ^ 2)) * q11EdgeS002G009082F01AtanH4) = N3.frac (-180528383862329406950852871511169633458051775) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-180528383862329406950852871511169633458051775 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1003518676977959450416377352391866388579247260871 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G009082F01AtanDown ^ 2)) * q11EdgeS002G009082F01AtanH4)) = N3.frac (1003518676977959450416377352391866388579247260871) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1003518676977959450416377352391866388579247260871 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1003518676977959450416377352391866388579247260871 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G009082F01AtanDown ^ 2)) * q11EdgeS002G009082F01AtanH4)) = q11EdgeS002G009082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082F01AtanDown ^ 2) 3 2 q11EdgeS002G009082F01AtanH4 q11EdgeS002G009082F01AtanH3 q11EdgeS002G009082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2a55690b713beca3 : q11EdgeS002G009082F01AtanH2 = N3.frac (2123282448846573887847905125924892384034269722166934885836632074595359293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G009082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082F01AtanH2_exact : hsum (-q11EdgeS002G009082F01AtanDown ^ 2) 2 4 = q11EdgeS002G009082F01AtanH2 := by
  have hBridge1 : q11EdgeS002G009082F01AtanDown = N3.frac (22121556945) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22121556945 : Int) * (22121556945 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (489363281670877733025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G009082F01AtanDown * q11EdgeS002G009082F01AtanDown) = N3.frac (489363281670877733025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F01AtanDown ^ 2) = (q11EdgeS002G009082F01AtanDown * q11EdgeS002G009082F01AtanDown) := pow_two q11EdgeS002G009082F01AtanDown
  have hBridge8 : (q11EdgeS002G009082F01AtanDown ^ 2) = N3.frac (489363281670877733025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082F01AtanDown ^ 2)) = N3.frac (-489363281670877733025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (489363281670877733025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082F01AtanH2 = N3.frac (2123282448846573887847905125924892384034269722166934885836632074595359293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2a55690b713beca3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082F01AtanH3 = N3.frac (1003518676977959450416377352391866388579247260871) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7edffd3439646264
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-489363281670877733025 : Int) * (1003518676977959450416377352391866388579247260871 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-491085192983951736399935931286291064134368252308834630685077266964775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G009082F01AtanDown ^ 2)) * q11EdgeS002G009082F01AtanH3) = N3.frac (-491085192983951736399935931286291064134368252308834630685077266964775) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-491085192983951736399935931286291064134368252308834630685077266964775 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2123282448846573887847905125924892384034269722166934885836632074595359293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G009082F01AtanDown ^ 2)) * q11EdgeS002G009082F01AtanH3)) = N3.frac (2123282448846573887847905125924892384034269722166934885836632074595359293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2123282448846573887847905125924892384034269722166934885836632074595359293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2123282448846573887847905125924892384034269722166934885836632074595359293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G009082F01AtanDown ^ 2)) * q11EdgeS002G009082F01AtanH3)) = q11EdgeS002G009082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082F01AtanDown ^ 2) 2 3 q11EdgeS002G009082F01AtanH3 q11EdgeS002G009082F01AtanH2 q11EdgeS002G009082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ac08f881e487f751 : q11EdgeS002G009082F01AtanH1 = N3.frac (641841416767837193532845540420420464960245504891069025004294533861475013688337175834790141160597) (((231 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G009082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082F01AtanH1_exact : hsum (-q11EdgeS002G009082F01AtanDown ^ 2) 1 5 = q11EdgeS002G009082F01AtanH1 := by
  have hBridge1 : q11EdgeS002G009082F01AtanDown = N3.frac (22121556945) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22121556945 : Int) * (22121556945 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (489363281670877733025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G009082F01AtanDown * q11EdgeS002G009082F01AtanDown) = N3.frac (489363281670877733025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F01AtanDown ^ 2) = (q11EdgeS002G009082F01AtanDown * q11EdgeS002G009082F01AtanDown) := pow_two q11EdgeS002G009082F01AtanDown
  have hBridge8 : (q11EdgeS002G009082F01AtanDown ^ 2) = N3.frac (489363281670877733025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082F01AtanDown ^ 2)) = N3.frac (-489363281670877733025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (489363281670877733025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082F01AtanH1 = N3.frac (641841416767837193532845540420420464960245504891069025004294533861475013688337175834790141160597) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ac08f881e487f751
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082F01AtanH2 = N3.frac (2123282448846573887847905125924892384034269722166934885836632074595359293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2a55690b713beca3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-489363281670877733025 : Int) * (2123282448846573887847905125924892384034269722166934885836632074595359293 : Int) * (((77 * 2 ^ 312 : Nat) : Int) : Int) = (-207811293416347395844027379463377336699738241339313652113024913767337735540371533934641350265 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G009082F01AtanDown ^ 2)) * q11EdgeS002G009082F01AtanH2) = N3.frac (-207811293416347395844027379463377336699738241339313652113024913767337735540371533934641350265) (((77 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 312 : Nat) : Int) + (-207811293416347395844027379463377336699738241339313652113024913767337735540371533934641350265 : Int) * 3) * (((231 * 2 ^ 312 : Nat) : Int) : Int) = (641841416767837193532845540420420464960245504891069025004294533861475013688337175834790141160597 : Int) * 3 * ((77 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G009082F01AtanDown ^ 2)) * q11EdgeS002G009082F01AtanH2)) = N3.frac (641841416767837193532845540420420464960245504891069025004294533861475013688337175834790141160597) (((231 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (641841416767837193532845540420420464960245504891069025004294533861475013688337175834790141160597 : Int) * ((231 * 2 ^ 312 : Nat) : Int) = (641841416767837193532845540420420464960245504891069025004294533861475013688337175834790141160597 : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G009082F01AtanDown ^ 2)) * q11EdgeS002G009082F01AtanH2)) = q11EdgeS002G009082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082F01AtanDown ^ 2) 1 4 q11EdgeS002G009082F01AtanH2 q11EdgeS002G009082F01AtanH1 q11EdgeS002G009082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_78e72ae12dc85be2 : q11EdgeS002G009082F01AtanH0 = N3.frac (194068388661824728778463167575489079269710547137590774167401743379708085166616777210260604335462638372005996716960117273) (((77 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G009082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082F01AtanH0_exact : hsum (-q11EdgeS002G009082F01AtanDown ^ 2) 0 6 = q11EdgeS002G009082F01AtanH0 := by
  have hBridge1 : q11EdgeS002G009082F01AtanDown = N3.frac (22121556945) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22121556945 : Int) * (22121556945 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (489363281670877733025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G009082F01AtanDown * q11EdgeS002G009082F01AtanDown) = N3.frac (489363281670877733025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F01AtanDown ^ 2) = (q11EdgeS002G009082F01AtanDown * q11EdgeS002G009082F01AtanDown) := pow_two q11EdgeS002G009082F01AtanDown
  have hBridge8 : (q11EdgeS002G009082F01AtanDown ^ 2) = N3.frac (489363281670877733025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082F01AtanDown ^ 2)) = N3.frac (-489363281670877733025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (489363281670877733025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082F01AtanH0 = N3.frac (194068388661824728778463167575489079269710547137590774167401743379708085166616777210260604335462638372005996716960117273) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_78e72ae12dc85be2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082F01AtanH1 = N3.frac (641841416767837193532845540420420464960245504891069025004294533861475013688337175834790141160597) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ac08f881e487f751
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-489363281670877733025 : Int) * (641841416767837193532845540420420464960245504891069025004294533861475013688337175834790141160597 : Int) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (-104697874007264779647942038018649561722407987262947012247446516414831723321476682788899768610225905889066019271871975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G009082F01AtanDown ^ 2)) * q11EdgeS002G009082F01AtanH1) = N3.frac (-104697874007264779647942038018649561722407987262947012247446516414831723321476682788899768610225905889066019271871975) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 390 : Nat) : Int) + (-104697874007264779647942038018649561722407987262947012247446516414831723321476682788899768610225905889066019271871975 : Int) * 1) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (194068388661824728778463167575489079269710547137590774167401743379708085166616777210260604335462638372005996716960117273 : Int) * 1 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G009082F01AtanDown ^ 2)) * q11EdgeS002G009082F01AtanH1)) = N3.frac (194068388661824728778463167575489079269710547137590774167401743379708085166616777210260604335462638372005996716960117273) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (194068388661824728778463167575489079269710547137590774167401743379708085166616777210260604335462638372005996716960117273 : Int) * ((77 * 2 ^ 390 : Nat) : Int) = (194068388661824728778463167575489079269710547137590774167401743379708085166616777210260604335462638372005996716960117273 : Int) * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G009082F01AtanDown ^ 2)) * q11EdgeS002G009082F01AtanH1)) = q11EdgeS002G009082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082F01AtanDown ^ 2) 0 5 q11EdgeS002G009082F01AtanH1 q11EdgeS002G009082F01AtanH0 q11EdgeS002G009082F01AtanH1_exact hBridge33
theorem q11EdgeS002G009082F01AtanP0_exact : (q11EdgeS002G009082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G009082F01AtanP0 := by
  have hBridge1 : q11EdgeS002G009082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G009082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c388899a13aeb801 : q11EdgeS002G009082F01AtanP1 = N3.frac (489363281670877733025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G009082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082F01AtanP1_exact : (q11EdgeS002G009082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G009082F01AtanP1 := by
  have hBridge1 : q11EdgeS002G009082F01AtanP1 = N3.frac (489363281670877733025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c388899a13aeb801
  have hBridge2 : q11EdgeS002G009082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G009082F01AtanDown = N3.frac (22121556945) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22121556945 : Int) * (22121556945 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (489363281670877733025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G009082F01AtanDown * q11EdgeS002G009082F01AtanDown) = N3.frac (489363281670877733025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082F01AtanDown ^ 2) = (q11EdgeS002G009082F01AtanDown * q11EdgeS002G009082F01AtanDown) := pow_two q11EdgeS002G009082F01AtanDown
  have hBridge10 : (q11EdgeS002G009082F01AtanDown ^ 2) = N3.frac (489363281670877733025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (489363281670877733025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (489363281670877733025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082F01AtanP0 * (q11EdgeS002G009082F01AtanDown ^ 2)) = N3.frac (489363281670877733025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (489363281670877733025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (489363281670877733025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082F01AtanP0 * (q11EdgeS002G009082F01AtanDown ^ 2)) = q11EdgeS002G009082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082F01AtanDown ^ 2) 0 q11EdgeS002G009082F01AtanP0 q11EdgeS002G009082F01AtanP1 q11EdgeS002G009082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e1909c6be24745a7 : q11EdgeS002G009082F01AtanP2 = N3.frac (239476421447690818615989042718763175650625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G009082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082F01AtanP2_exact : (q11EdgeS002G009082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G009082F01AtanP2 := by
  have hBridge1 : q11EdgeS002G009082F01AtanP2 = N3.frac (239476421447690818615989042718763175650625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e1909c6be24745a7
  have hBridge2 : q11EdgeS002G009082F01AtanP1 = N3.frac (489363281670877733025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c388899a13aeb801
  have hBridge3 : q11EdgeS002G009082F01AtanDown = N3.frac (22121556945) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22121556945 : Int) * (22121556945 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (489363281670877733025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G009082F01AtanDown * q11EdgeS002G009082F01AtanDown) = N3.frac (489363281670877733025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082F01AtanDown ^ 2) = (q11EdgeS002G009082F01AtanDown * q11EdgeS002G009082F01AtanDown) := pow_two q11EdgeS002G009082F01AtanDown
  have hBridge10 : (q11EdgeS002G009082F01AtanDown ^ 2) = N3.frac (489363281670877733025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (489363281670877733025 : Int) * (489363281670877733025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (239476421447690818615989042718763175650625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082F01AtanP1 * (q11EdgeS002G009082F01AtanDown ^ 2)) = N3.frac (239476421447690818615989042718763175650625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (239476421447690818615989042718763175650625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (239476421447690818615989042718763175650625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082F01AtanP1 * (q11EdgeS002G009082F01AtanDown ^ 2)) = q11EdgeS002G009082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082F01AtanDown ^ 2) 1 q11EdgeS002G009082F01AtanP1 q11EdgeS002G009082F01AtanP2 q11EdgeS002G009082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2d3bb07bbbba2cc9 : q11EdgeS002G009082F01AtanP3 = N3.frac (117190967482440147605262582019104304895772881612966179424390625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G009082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082F01AtanP3_exact : (q11EdgeS002G009082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G009082F01AtanP3 := by
  have hBridge1 : q11EdgeS002G009082F01AtanP3 = N3.frac (117190967482440147605262582019104304895772881612966179424390625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2d3bb07bbbba2cc9
  have hBridge2 : q11EdgeS002G009082F01AtanP2 = N3.frac (239476421447690818615989042718763175650625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e1909c6be24745a7
  have hBridge3 : q11EdgeS002G009082F01AtanDown = N3.frac (22121556945) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22121556945 : Int) * (22121556945 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (489363281670877733025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G009082F01AtanDown * q11EdgeS002G009082F01AtanDown) = N3.frac (489363281670877733025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082F01AtanDown ^ 2) = (q11EdgeS002G009082F01AtanDown * q11EdgeS002G009082F01AtanDown) := pow_two q11EdgeS002G009082F01AtanDown
  have hBridge10 : (q11EdgeS002G009082F01AtanDown ^ 2) = N3.frac (489363281670877733025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (239476421447690818615989042718763175650625 : Int) * (489363281670877733025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (117190967482440147605262582019104304895772881612966179424390625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082F01AtanP2 * (q11EdgeS002G009082F01AtanDown ^ 2)) = N3.frac (117190967482440147605262582019104304895772881612966179424390625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (117190967482440147605262582019104304895772881612966179424390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (117190967482440147605262582019104304895772881612966179424390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082F01AtanP2 * (q11EdgeS002G009082F01AtanDown ^ 2)) = q11EdgeS002G009082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082F01AtanDown ^ 2) 2 q11EdgeS002G009082F01AtanP2 q11EdgeS002G009082F01AtanP3 q11EdgeS002G009082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f7c116454c9cef52 : q11EdgeS002G009082F01AtanP4 = N3.frac (57348956429392031113861527724065430909854603686440221426932943573871206892062890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G009082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082F01AtanP4_exact : (q11EdgeS002G009082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G009082F01AtanP4 := by
  have hBridge1 : q11EdgeS002G009082F01AtanP4 = N3.frac (57348956429392031113861527724065430909854603686440221426932943573871206892062890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f7c116454c9cef52
  have hBridge2 : q11EdgeS002G009082F01AtanP3 = N3.frac (117190967482440147605262582019104304895772881612966179424390625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2d3bb07bbbba2cc9
  have hBridge3 : q11EdgeS002G009082F01AtanDown = N3.frac (22121556945) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22121556945 : Int) * (22121556945 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (489363281670877733025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G009082F01AtanDown * q11EdgeS002G009082F01AtanDown) = N3.frac (489363281670877733025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082F01AtanDown ^ 2) = (q11EdgeS002G009082F01AtanDown * q11EdgeS002G009082F01AtanDown) := pow_two q11EdgeS002G009082F01AtanDown
  have hBridge10 : (q11EdgeS002G009082F01AtanDown ^ 2) = N3.frac (489363281670877733025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (117190967482440147605262582019104304895772881612966179424390625 : Int) * (489363281670877733025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (57348956429392031113861527724065430909854603686440221426932943573871206892062890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082F01AtanP3 * (q11EdgeS002G009082F01AtanDown ^ 2)) = N3.frac (57348956429392031113861527724065430909854603686440221426932943573871206892062890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (57348956429392031113861527724065430909854603686440221426932943573871206892062890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (57348956429392031113861527724065430909854603686440221426932943573871206892062890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082F01AtanP3 * (q11EdgeS002G009082F01AtanDown ^ 2)) = q11EdgeS002G009082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082F01AtanDown ^ 2) 3 q11EdgeS002G009082F01AtanP3 q11EdgeS002G009082F01AtanP4 q11EdgeS002G009082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_91dc5787f3a22f9e : q11EdgeS002G009082F01AtanP5 = N3.frac (28064473518687467061833386099388809302009468118524101621369230717377283539658665917662048553228525390625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G009082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082F01AtanP5_exact : (q11EdgeS002G009082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G009082F01AtanP5 := by
  have hBridge1 : q11EdgeS002G009082F01AtanP5 = N3.frac (28064473518687467061833386099388809302009468118524101621369230717377283539658665917662048553228525390625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_91dc5787f3a22f9e
  have hBridge2 : q11EdgeS002G009082F01AtanP4 = N3.frac (57348956429392031113861527724065430909854603686440221426932943573871206892062890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f7c116454c9cef52
  have hBridge3 : q11EdgeS002G009082F01AtanDown = N3.frac (22121556945) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22121556945 : Int) * (22121556945 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (489363281670877733025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G009082F01AtanDown * q11EdgeS002G009082F01AtanDown) = N3.frac (489363281670877733025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082F01AtanDown ^ 2) = (q11EdgeS002G009082F01AtanDown * q11EdgeS002G009082F01AtanDown) := pow_two q11EdgeS002G009082F01AtanDown
  have hBridge10 : (q11EdgeS002G009082F01AtanDown ^ 2) = N3.frac (489363281670877733025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (57348956429392031113861527724065430909854603686440221426932943573871206892062890625 : Int) * (489363281670877733025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (28064473518687467061833386099388809302009468118524101621369230717377283539658665917662048553228525390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082F01AtanP4 * (q11EdgeS002G009082F01AtanDown ^ 2)) = N3.frac (28064473518687467061833386099388809302009468118524101621369230717377283539658665917662048553228525390625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28064473518687467061833386099388809302009468118524101621369230717377283539658665917662048553228525390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (28064473518687467061833386099388809302009468118524101621369230717377283539658665917662048553228525390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082F01AtanP4 * (q11EdgeS002G009082F01AtanDown ^ 2)) = q11EdgeS002G009082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082F01AtanDown ^ 2) 4 q11EdgeS002G009082F01AtanP4 q11EdgeS002G009082F01AtanP5 q11EdgeS002G009082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0956bf6339307b05 : q11EdgeS002G009082F01AtanP6 = N3.frac (13733722859470344067715408572858839381332184934131995795452127760870647587996924828268829402326160769415490799451152587890625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G009082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082F01AtanP6_exact : (q11EdgeS002G009082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G009082F01AtanP6 := by
  have hBridge1 : q11EdgeS002G009082F01AtanP6 = N3.frac (13733722859470344067715408572858839381332184934131995795452127760870647587996924828268829402326160769415490799451152587890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0956bf6339307b05
  have hBridge2 : q11EdgeS002G009082F01AtanP5 = N3.frac (28064473518687467061833386099388809302009468118524101621369230717377283539658665917662048553228525390625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_91dc5787f3a22f9e
  have hBridge3 : q11EdgeS002G009082F01AtanDown = N3.frac (22121556945) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22121556945 : Int) * (22121556945 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (489363281670877733025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G009082F01AtanDown * q11EdgeS002G009082F01AtanDown) = N3.frac (489363281670877733025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082F01AtanDown ^ 2) = (q11EdgeS002G009082F01AtanDown * q11EdgeS002G009082F01AtanDown) := pow_two q11EdgeS002G009082F01AtanDown
  have hBridge10 : (q11EdgeS002G009082F01AtanDown ^ 2) = N3.frac (489363281670877733025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28064473518687467061833386099388809302009468118524101621369230717377283539658665917662048553228525390625 : Int) * (489363281670877733025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (13733722859470344067715408572858839381332184934131995795452127760870647587996924828268829402326160769415490799451152587890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082F01AtanP5 * (q11EdgeS002G009082F01AtanDown ^ 2)) = N3.frac (13733722859470344067715408572858839381332184934131995795452127760870647587996924828268829402326160769415490799451152587890625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13733722859470344067715408572858839381332184934131995795452127760870647587996924828268829402326160769415490799451152587890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (13733722859470344067715408572858839381332184934131995795452127760870647587996924828268829402326160769415490799451152587890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082F01AtanP5 * (q11EdgeS002G009082F01AtanDown ^ 2)) = q11EdgeS002G009082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082F01AtanDown ^ 2) 5 q11EdgeS002G009082F01AtanP5 q11EdgeS002G009082F01AtanP6 q11EdgeS002G009082F01AtanP5_exact hBridge19
def q11EdgeS002G009082F01AtanSeries : QI := ⟨((16867608172910521661633245703568682520710638177303192323599463544432334706370264769980640286903670476036007446312312683019621800191331067822129326482237795 : Rat) / (1001 * 2 ^ 507)), ((16867608173291975602324769518750141845418453691691152957628477031409876448733433507739491357621671516994943066620760527281324077287710468741624179215586973 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS002G009082F01AtanShifted : QI := ⟨((16867608172910521661633245703568682520710638177303192323599463544432334706370264769980640286903670476036007446312312683019621800191331067822129326482237795 : Rat) / (1001 * 2 ^ 507)), ((16867608173291975602324769518750141845418453691691152957628477031409876448733433507739491357621671516994943066620760527281324077287710468741624179215586973 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS002G009082F01AtanPositive : QI := ⟨((61220624806364477302256234943228729336687392310474743548505740508455712036902986330436576211638727382316957896082809738831909629632123546659087583897751097612721543327219 : Rat) / (95462799072265625 * 2 ^ 507)), ((61220624806400855585069172562840855081727624526524280611618484176759637624471054312138995323467215898914644069736995518737118820231170204680140878648623251486707252318733 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS002G009082F01AtanValue : QI := ⟨((420722392029 : Rat) / 274877906944), ((841444784059 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_14b107c0abd87fa3 : q11EdgeS002G009082F01AtanSeries.lo = N3.frac (16867608172910521661633245703568682520710638177303192323599463544432334706370264769980640286903670476036007446312312683019621800191331067822129326482237795) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G009082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8c332f121b9ba526 : q11EdgeS002G009082F01AtanSeries.hi = N3.frac (16867608173291975602324769518750141845418453691691152957628477031409876448733433507739491357621671516994943066620760527281324077287710468741624179215586973) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G009082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082F01AtanSeries_exact : atser q11EdgeS002G009082F01AtanRatio = q11EdgeS002G009082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G009082F01AtanRatio q11EdgeS002G009082F01AtanDown q11EdgeS002G009082F01AtanUp q11EdgeS002G009082F01AtanH0 q11EdgeS002G009082F01AtanP6 q11EdgeS002G009082F01AtanSeries
    q11EdgeS002G009082F01AtanDown_exact q11EdgeS002G009082F01AtanUp_exact q11EdgeS002G009082F01AtanH0_exact q11EdgeS002G009082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082F01AtanDown = N3.frac (22121556945) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G009082F01AtanUp = N3.frac (44243113891) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G009082F01AtanH0 = N3.frac (194068388661824728778463167575489079269710547137590774167401743379708085166616777210260604335462638372005996716960117273) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_78e72ae12dc85be2
  have hBridge7 : q11EdgeS002G009082F01AtanP6 = N3.frac (13733722859470344067715408572858839381332184934131995795452127760870647587996924828268829402326160769415490799451152587890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0956bf6339307b05
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (22121556945 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22121556945 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G009082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (22121556945 : Int) * (194068388661824728778463167575489079269710547137590774167401743379708085166616777210260604335462638372005996716960117273 : Int) * (((77 * 2 ^ 429 : Nat) : Int) : Int) = (4293094911006948085281953251106259253290520882171321060850812628866489163490222850049158197097050637666272750255716281548547610985 : Int) * 549755813888 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G009082F01AtanDown * q11EdgeS002G009082F01AtanH0) = N3.frac (4293094911006948085281953251106259253290520882171321060850812628866489163490222850049158197097050637666272750255716281548547610985) (((77 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (22121556945 : Int) * (13733722859470344067715408572858839381332184934131995795452127760870647587996924828268829402326160769415490799451152587890625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (303811332302621448832709346798437996820748498981672019135594816283515373396900871073433255392048480923849794085182246718906578369140625 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G009082F01AtanDown * q11EdgeS002G009082F01AtanP6) = N3.frac (303811332302621448832709346798437996820748498981672019135594816283515373396900871073433255392048480923849794085182246718906578369140625) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (303811332302621448832709346798437996820748498981672019135594816283515373396900871073433255392048480923849794085182246718906578369140625 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (303811332302621448832709346798437996820748498981672019135594816283515373396900871073433255392048480923849794085182246718906578369140625 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G009082F01AtanDown * q11EdgeS002G009082F01AtanP6) / (13 : Rat)) = N3.frac (303811332302621448832709346798437996820748498981672019135594816283515373396900871073433255392048480923849794085182246718906578369140625) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((4293094911006948085281953251106259253290520882171321060850812628866489163490222850049158197097050637666272750255716281548547610985 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (303811332302621448832709346798437996820748498981672019135594816283515373396900871073433255392048480923849794085182246718906578369140625 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (16867608172910521661633245703568682520710638177303192323599463544432334706370264769980640286903670476036007446312312683019621800191331067822129326482237795 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G009082F01AtanDown * q11EdgeS002G009082F01AtanH0) - ((q11EdgeS002G009082F01AtanDown * q11EdgeS002G009082F01AtanP6) / (13 : Rat))) = N3.frac (16867608172910521661633245703568682520710638177303192323599463544432334706370264769980640286903670476036007446312312683019621800191331067822129326482237795) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((4293094911006948085281953251106259253290520882171321060850812628866489163490222850049158197097050637666272750255716281548547610985 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (303811332302621448832709346798437996820748498981672019135594816283515373396900871073433255392048480923849794085182246718906578369140625 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (16867608172910521708420190878172385640947877584262643833994732387609825653251866477642007790026404621344728776687778745292490089309397062533742395329894045 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G009082F01AtanDown * q11EdgeS002G009082F01AtanH0) + ((q11EdgeS002G009082F01AtanDown * q11EdgeS002G009082F01AtanP6) / (13 : Rat))) = N3.frac (16867608172910521708420190878172385640947877584262643833994732387609825653251866477642007790026404621344728776687778745292490089309397062533742395329894045) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((44243113891 : Int) * 549755813888 - (22121556945 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G009082F01AtanUp - q11EdgeS002G009082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((16867608172910521708420190878172385640947877584262643833994732387609825653251866477642007790026404621344728776687778745292490089309397062533742395329894045 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 507 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (16867608173291975602324769518750141845418453691691152957628477031409876448733433507739491357621671516994943066620760527281324077287710468741624179215586973 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G009082F01AtanDown * q11EdgeS002G009082F01AtanH0) + ((q11EdgeS002G009082F01AtanDown * q11EdgeS002G009082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G009082F01AtanUp - q11EdgeS002G009082F01AtanDown)) = N3.frac (16867608173291975602324769518750141845418453691691152957628477031409876448733433507739491357621671516994943066620760527281324077287710468741624179215586973) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G009082F01AtanSeries.lo = N3.frac (16867608172910521661633245703568682520710638177303192323599463544432334706370264769980640286903670476036007446312312683019621800191331067822129326482237795) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_14b107c0abd87fa3
  have hBridge52 : q11EdgeS002G009082F01AtanSeries.hi = N3.frac (16867608173291975602324769518750141845418453691691152957628477031409876448733433507739491357621671516994943066620760527281324077287710468741624179215586973) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8c332f121b9ba526
  have hInt53 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (16867608172910521661633245703568682520710638177303192323599463544432334706370264769980640286903670476036007446312312683019621800191331067822129326482237795 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (16867608172910521661633245703568682520710638177303192323599463544432334706370264769980640286903670476036007446312312683019621800191331067822129326482237795 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G009082F01AtanDown * q11EdgeS002G009082F01AtanH0) - ((q11EdgeS002G009082F01AtanDown * q11EdgeS002G009082F01AtanP6) / (13 : Rat))) = q11EdgeS002G009082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (16867608173291975602324769518750141845418453691691152957628477031409876448733433507739491357621671516994943066620760527281324077287710468741624179215586973 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (16867608173291975602324769518750141845418453691691152957628477031409876448733433507739491357621671516994943066620760527281324077287710468741624179215586973 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G009082F01AtanDown * q11EdgeS002G009082F01AtanH0) + ((q11EdgeS002G009082F01AtanDown * q11EdgeS002G009082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G009082F01AtanUp - q11EdgeS002G009082F01AtanDown)) = q11EdgeS002G009082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_cea01b764419a4f0 : q11EdgeS002G009082F01AtanShifted.lo = N3.frac (16867608172910521661633245703568682520710638177303192323599463544432334706370264769980640286903670476036007446312312683019621800191331067822129326482237795) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G009082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f0d98733d46e0880 : q11EdgeS002G009082F01AtanShifted.hi = N3.frac (16867608173291975602324769518750141845418453691691152957628477031409876448733433507739491357621671516994943066620760527281324077287710468741624179215586973) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G009082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082F01AtanShifted_exact : atanS q11EdgeS002G009082F01AtanReduced = q11EdgeS002G009082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G009082F01AtanReduced q11EdgeS002G009082F01AtanRatio q11EdgeS002G009082F01AtanIndex q11EdgeS002G009082F01AtanSeries q11EdgeS002G009082F01AtanShifted
    q11EdgeS002G009082F01AtanIndex_exact q11EdgeS002G009082F01AtanRatio_exact q11EdgeS002G009082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082F01AtanSeries.lo = N3.frac (16867608172910521661633245703568682520710638177303192323599463544432334706370264769980640286903670476036007446312312683019621800191331067822129326482237795) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_14b107c0abd87fa3
  have hBridge5 : q11EdgeS002G009082F01AtanSeries.hi = N3.frac (16867608173291975602324769518750141845418453691691152957628477031409876448733433507739491357621671516994943066620760527281324077287710468741624179215586973) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8c332f121b9ba526
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (16867608172910521661633245703568682520710638177303192323599463544432334706370264769980640286903670476036007446312312683019621800191331067822129326482237795 : Int) * 1) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (16867608172910521661633245703568682520710638177303192323599463544432334706370264769980640286903670476036007446312312683019621800191331067822129326482237795 : Int) * 1 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G009082F01AtanSeries.lo) = N3.frac (16867608172910521661633245703568682520710638177303192323599463544432334706370264769980640286903670476036007446312312683019621800191331067822129326482237795) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (16867608173291975602324769518750141845418453691691152957628477031409876448733433507739491357621671516994943066620760527281324077287710468741624179215586973 : Int) * 1) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (16867608173291975602324769518750141845418453691691152957628477031409876448733433507739491357621671516994943066620760527281324077287710468741624179215586973 : Int) * 1 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G009082F01AtanSeries.hi) = N3.frac (16867608173291975602324769518750141845418453691691152957628477031409876448733433507739491357621671516994943066620760527281324077287710468741624179215586973) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G009082F01AtanShifted.lo = N3.frac (16867608172910521661633245703568682520710638177303192323599463544432334706370264769980640286903670476036007446312312683019621800191331067822129326482237795) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cea01b764419a4f0
  have hBridge17 : q11EdgeS002G009082F01AtanShifted.hi = N3.frac (16867608173291975602324769518750141845418453691691152957628477031409876448733433507739491357621671516994943066620760527281324077287710468741624179215586973) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f0d98733d46e0880
  have hInt18 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (16867608172910521661633245703568682520710638177303192323599463544432334706370264769980640286903670476036007446312312683019621800191331067822129326482237795 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (16867608172910521661633245703568682520710638177303192323599463544432334706370264769980640286903670476036007446312312683019621800191331067822129326482237795 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G009082F01AtanSeries.lo) = q11EdgeS002G009082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (16867608173291975602324769518750141845418453691691152957628477031409876448733433507739491357621671516994943066620760527281324077287710468741624179215586973 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (16867608173291975602324769518750141845418453691691152957628477031409876448733433507739491357621671516994943066620760527281324077287710468741624179215586973 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G009082F01AtanSeries.hi) = q11EdgeS002G009082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G009082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_5e96cefd02009a1a : q11EdgeS002G009082F01AtanPositive.lo = N3.frac (61220624806364477302256234943228729336687392310474743548505740508455712036902986330436576211638727382316957896082809738831909629632123546659087583897751097612721543327219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G009082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c1dcf748b29bb7e5 : q11EdgeS002G009082F01AtanPositive.hi = N3.frac (61220624806400855585069172562840855081727624526524280611618484176759637624471054312138995323467215898914644069736995518737118820231170204680140878648623251486707252318733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G009082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082F01AtanPositive_exact : atanP q11EdgeS002G009082F01AtanMagnitude = q11EdgeS002G009082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G009082F01AtanMagnitude q11EdgeS002G009082F01AtanReduced q11EdgeS002G009082F01AtanShifted q11EdgeS002G009082F01AtanPositive
    q11EdgeS002G009082F01AtanReduced_exact q11EdgeS002G009082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082F01AtanMagnitude = N3.frac (4757758505413777373) (191446862500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (191446862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 191446862499999999 rfl
  have hInt7 : (1 : Int) * 191446862500000000 < (4757758505413777373 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4566311642913777372 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G009082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G009082F01AtanShifted.lo = N3.frac (16867608172910521661633245703568682520710638177303192323599463544432334706370264769980640286903670476036007446312312683019621800191331067822129326482237795) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cea01b764419a4f0
  have hBridge24 : q11EdgeS002G009082F01AtanShifted.hi = N3.frac (16867608173291975602324769518750141845418453691691152957628477031409876448733433507739491357621671516994943066620760527281324077287710468741624179215586973) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f0d98733d46e0880
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) - (16867608173291975602324769518750141845418453691691152957628477031409876448733433507739491357621671516994943066620760527281324077287710468741624179215586973 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (61220624806364477302256234943228729336687392310474743548505740508455712036902986330436576211638727382316957896082809738831909629632123546659087583897751097612721543327219 : Int) * 100000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G009082F01AtanShifted.hi) = N3.frac (61220624806364477302256234943228729336687392310474743548505740508455712036902986330436576211638727382316957896082809738831909629632123546659087583897751097612721543327219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) - (16867608172910521661633245703568682520710638177303192323599463544432334706370264769980640286903670476036007446312312683019621800191331067822129326482237795 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (61220624806400855585069172562840855081727624526524280611618484176759637624471054312138995323467215898914644069736995518737118820231170204680140878648623251486707252318733 : Int) * 200000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G009082F01AtanShifted.lo) = N3.frac (61220624806400855585069172562840855081727624526524280611618484176759637624471054312138995323467215898914644069736995518737118820231170204680140878648623251486707252318733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G009082F01AtanPositive.lo = N3.frac (61220624806364477302256234943228729336687392310474743548505740508455712036902986330436576211638727382316957896082809738831909629632123546659087583897751097612721543327219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5e96cefd02009a1a
  have hBridge46 : q11EdgeS002G009082F01AtanPositive.hi = N3.frac (61220624806400855585069172562840855081727624526524280611618484176759637624471054312138995323467215898914644069736995518737118820231170204680140878648623251486707252318733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c1dcf748b29bb7e5
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (61220624806364477302256234943228729336687392310474743548505740508455712036902986330436576211638727382316957896082809738831909629632123546659087583897751097612721543327219 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (61220624806364477302256234943228729336687392310474743548505740508455712036902986330436576211638727382316957896082809738831909629632123546659087583897751097612721543327219 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G009082F01AtanShifted.hi) = q11EdgeS002G009082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (61220624806400855585069172562840855081727624526524280611618484176759637624471054312138995323467215898914644069736995518737118820231170204680140878648623251486707252318733 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (61220624806400855585069172562840855081727624526524280611618484176759637624471054312138995323467215898914644069736995518737118820231170204680140878648623251486707252318733 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G009082F01AtanShifted.lo) = q11EdgeS002G009082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G009082F01AtanValue_exact : atanI q11EdgeS002G009082F01AtanArgument = q11EdgeS002G009082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G009082F01AtanArgument q11EdgeS002G009082F01AtanMagnitude q11EdgeS002G009082F01AtanPositive q11EdgeS002G009082F01AtanValue
    q11EdgeS002G009082F01AtanMagnitude_exact q11EdgeS002G009082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082F01AtanArgument = N3.frac (4757758505413777373) (191446862500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (191446862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 191446862499999999 rfl
  have hInt7 : (0 : Int) * 191446862500000000 ≤ (4757758505413777373 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4757758505413777373 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G009082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G009082F01AtanPositive.lo = N3.frac (61220624806364477302256234943228729336687392310474743548505740508455712036902986330436576211638727382316957896082809738831909629632123546659087583897751097612721543327219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5e96cefd02009a1a
  have hBridge10 : q11EdgeS002G009082F01AtanPositive.hi = N3.frac (61220624806400855585069172562840855081727624526524280611618484176759637624471054312138995323467215898914644069736995518737118820231170204680140878648623251486707252318733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c1dcf748b29bb7e5
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1682889568116 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (61220624806364477302256234943228729336687392310474743548505740508455712036902986330436576211638727382316957896082809738831909629632123546659087583897751097612721543327219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 35813920347028870710728282015379213592871540378442224328558093629334591418718976256165716766128524822512715306977257926037308916480009611897617913329331749133473697234944 rfl
  have hInt13 : (61220624806364477302256234943228729336687392310474743548505740508455712036902986330436576211638727382316957896082809738831909629632123546659087583897751097612721543327219 : Int) * 1099511627776 < ((1682889568116 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4184419478459874551517846970514667649424097903895518033170112662953371596430916681311741271203385105563915196095100851797486906303575330074816853723468250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS002G009082F01AtanPositive.lo) = N3.frac (1682889568116) 1099511627776 := root129_rdn_cert (1682889568116 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1682889568118 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (61220624806400855585069172562840855081727624526524280611618484176759637624471054312138995323467215898914644069736995518737118820231170204680140878648623251486707252318733 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 35813925472888851700557232706267814828238110610439718113116527214790284164622904602201843342842133004158897783393527285555740608197539659504541447933703023354471207927807 rfl
  have hInt17 : (61220624806400855585069172562840855081727624526524280611618484176759637624471054312138995323467215898914644069736995518737118820231170204680140878648623251486707252318733 : Int) * 1099511627776 ≤ (1682889568118 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4184414352599893561688896279626066414057527671898024248611679077497678850526988335275614694489776923917732719678831492279055214586045282467893319119096976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS002G009082F01AtanPositive.hi) = N3.frac (1682889568118) 1099511627776 := root129_rup_cert (1682889568118 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G009082F01AtanValue.lo = N3.frac (420722392029) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G009082F01AtanValue.hi = N3.frac (841444784059) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1682889568116 : Int) * 274877906944 = (420722392029 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G009082F01AtanPositive.lo) = q11EdgeS002G009082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1682889568118 : Int) * 549755813888 = (841444784059 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G009082F01AtanPositive.hi) = q11EdgeS002G009082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G009082F01 : EV := ⟨⟨((903332612209 : Rat) / 549755813888), ((225833153053 : Rat) / 137438953472)⟩, ⟨((2991422089053 : Rat) / 2199023255552), ((2991422089055 : Rat) / 2199023255552)⟩, ⟨((420722392029 : Rat) / 274877906944), ((841444784059 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G009082F01AtU_exact : edge q11EdgeS002G009082F01U q11EdgeS002G009082Y = q11EdgeS002G009082F01 := by
  refine q11Edge082_exact q11EdgeS002G009082F01U q11EdgeS002G009082Y q11EdgeS002G009082F01LogArgument q11EdgeS002G009082F01AtanArgument q11EdgeS002G009082F01LogValue q11EdgeS002G009082F01AtanValue q11EdgeS002G009082F01
    q11EdgeS002G009082F01LogArgument_exact q11EdgeS002G009082F01AtanArgument_exact q11EdgeS002G009082F01LogValue_exact q11EdgeS002G009082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082F01U = N3.frac (1222743935891340784861) (313977208394829445000) := rfl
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
  have hInt18 : (0 : Int) * 313977208394829445000 ≤ (1222743935891340784861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1222743935891340784861 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G009082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62795441678965889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62795441678965888 rfl
  have hInt22 : (0 : Int) * 62795441678965889 ≤ (9840368732500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9840368732500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G009082F01LogValue.lo = N3.frac (2991422089053) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G009082F01LogValue.hi = N3.frac (2991422089055) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2991422089053 : Int) * (2199023255552 : Int) = (2991422089053 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082F01LogValue.lo) = N3.frac (2991422089053) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2991422089055 : Int) * (2199023255552 : Int) = (2991422089055 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082F01LogValue.hi) = N3.frac (2991422089055) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G009082F01AtanValue.lo = N3.frac (420722392029) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G009082F01AtanValue.hi = N3.frac (841444784059) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2991422089053 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (792398833501 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082F01LogValue.lo) - (1 : Rat)) = N3.frac (792398833501) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (690443182973526590347689328640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1222743935891340784861 : Int) * (792398833501 : Int) * (690443182973526590347689328640000 : Int) = (968900868470719964610722200428361 : Int) * 313977208394829445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G009082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082F01LogValue.lo) - (1 : Rat))) = N3.frac (968900868470719964610722200428361) (690443182973526590347689328640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62795441678965889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (539408736698067648709132288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9840368732500000 : Int) * (420722392029 : Int) * (539408736698067648709132288 : Int) = (129376983487024338538828125 : Int) * 62795441678965889 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G009082Y * q11EdgeS002G009082F01AtanValue.lo) = N3.frac (129376983487024338538828125) (539408736698067648709132288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (690443182973526590347689328640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (539408736698067648709132288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (690443182973526590347689328640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((968900868470719964610722200428361 : Int) * 539408736698067648709132288 + (129376983487024338538828125 : Int) * 690443182973526590347689328640000) * (690443182973526590347689328640000 : Int) = (1134503407334111117940422200428361 : Int) * 690443182973526590347689328640000 * 539408736698067648709132288 := rfl
  have hBridge57 : ((q11EdgeS002G009082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082F01AtanValue.lo)) = N3.frac (1134503407334111117940422200428361) (690443182973526590347689328640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2991422089055 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (792398833503 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082F01LogValue.hi) - (1 : Rat)) = N3.frac (792398833503) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (690443182973526590347689328640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1222743935891340784861 : Int) * (792398833503 : Int) * (690443182973526590347689328640000 : Int) = (968900868473165452482504881998083 : Int) * 313977208394829445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G009082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082F01LogValue.hi) - (1 : Rat))) = N3.frac (968900868473165452482504881998083) (690443182973526590347689328640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62795441678965889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1078817473396135297418264576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (9840368732500000 : Int) * (841444784059 : Int) * (1078817473396135297418264576 : Int) = (258753966974356188600546875 : Int) * 62795441678965889 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G009082Y * q11EdgeS002G009082F01AtanValue.hi) = N3.frac (258753966974356188600546875) (1078817473396135297418264576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (690443182973526590347689328640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1078817473396135297418264576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (690443182973526590347689328640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((968900868473165452482504881998083 : Int) * 1078817473396135297418264576 + (258753966974356188600546875 : Int) * 690443182973526590347689328640000) * (690443182973526590347689328640000 : Int) = (1134503407336753413186854881998083 : Int) * 690443182973526590347689328640000 * 1078817473396135297418264576 := rfl
  have hBridge77 : ((q11EdgeS002G009082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082F01AtanValue.hi)) = N3.frac (1134503407336753413186854881998083) (690443182973526590347689328640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (690443182973526590347689328640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1806665224418 : Int) * 690443182973526590347689328640000 ≤ (1134503407334111117940422200428361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 602238073334236606545572854235136 rfl
  have hInt80 : (1134503407334111117940422200428361 : Int) * 1099511627776 < ((1806665224418 : Int)+1) * 690443182973526590347689328640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88205109639289983802116474404863 rfl
  have hBridge81 : (rdn ((q11EdgeS002G009082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082F01AtanValue.lo))) = N3.frac (1806665224418) 1099511627776 := root129_rdn_cert (1806665224418 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (690443182973526590347689328640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1806665224424 : Int)-1) * 690443182973526590347689328640000 < (1134503407336753413186854881998083 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55256505936588424736837266833407 rfl
  have hInt84 : (1134503407336753413186854881998083 : Int) * 1099511627776 ≤ (1806665224424 : Int) * 690443182973526590347689328640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 635186677036938165610852061806592 rfl
  have hBridge85 : (rup ((q11EdgeS002G009082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082F01AtanValue.hi))) = N3.frac (1806665224424) 1099511627776 := root129_rup_cert (1806665224424 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G009082F01.g.lo = N3.frac (903332612209) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1806665224418 : Int) * 549755813888 = (903332612209 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G009082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082F01AtanValue.lo))) = q11EdgeS002G009082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G009082F01.g.hi = N3.frac (225833153053) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1806665224424 : Int) * 137438953472 = (225833153053 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G009082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082F01AtanValue.hi))) = q11EdgeS002G009082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G009082F01.l.lo = N3.frac (2991422089053) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2991422089053 : Int) * 2199023255552 = (2991422089053 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082F01LogValue.lo) = q11EdgeS002G009082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G009082F01.l.hi = N3.frac (2991422089055) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2991422089055 : Int) * 2199023255552 = (2991422089055 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082F01LogValue.hi) = q11EdgeS002G009082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G009082F01.a.lo = N3.frac (420722392029) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (420722392029 : Int) * 274877906944 = (420722392029 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G009082F01AtanValue.lo = q11EdgeS002G009082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G009082F01.a.hi = N3.frac (841444784059) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (841444784059 : Int) * 549755813888 = (841444784059 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G009082F01AtanValue.hi = q11EdgeS002G009082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G009082F01_exact : edge (q11EdgeS002G009082X + frequencyEdge 1) q11EdgeS002G009082Y = q11EdgeS002G009082F01 := by
  rw [q11EdgeS002G009082F01U_exact]
  exact q11EdgeS002G009082F01AtU_exact

end Li2Lean.P0.Q11Data
end
