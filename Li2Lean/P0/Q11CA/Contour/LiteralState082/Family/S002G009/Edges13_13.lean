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
def q11EdgeS002G009082F04U : Rat := ((2164675561075829119861 : Rat) / 313977208394829445000)
def q11EdgeS002G009082F04LogArgument : Rat := ((4688241106138744697570149139460893904659321 : Rat) / 98581687391410157710469410639008025000000)
def q11EdgeS002G009082F04AtanArgument : Rat := ((2164675561075829119861 : Rat) / 49201843662500000000)
theorem q11EdgeS002G009082F04U_exact : q11EdgeS002G009082X + frequencyEdge 4 = q11EdgeS002G009082F04U := by
  have hBridge1 : q11EdgeS002G009082X = N3.frac (751778123299096617361) (313977208394829445000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751778123299096617361 : Int) * 2 + (9 : Int) * 313977208394829445000) * (313977208394829445000 : Int) = (2164675561075829119861 : Int) * 313977208394829445000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G009082X + frequencyEdge 4) = N3.frac (2164675561075829119861) (313977208394829445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G009082F04U = N3.frac (2164675561075829119861) (313977208394829445000) := rfl
  have hInt9 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2164675561075829119861 : Int) * 313977208394829445000 = (2164675561075829119861 : Int) * 313977208394829445000 := rfl
  have hBridge12 : (q11EdgeS002G009082X + frequencyEdge 4) = q11EdgeS002G009082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G009082F04LogArgument_exact : q11EdgeS002G009082F04U ^ 2 + q11EdgeS002G009082Y ^ 2 = q11EdgeS002G009082F04LogArgument := by
  have hBridge1 : q11EdgeS002G009082F04U = N3.frac (2164675561075829119861) (313977208394829445000) := rfl
  have hInt2 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2164675561075829119861 : Int) * (2164675561075829119861 : Int) * (98581687391410157710469410639008025000000 : Int) = (4685820284718955606156242889460893904659321 : Int) * 313977208394829445000 * 313977208394829445000 := rfl
  have hBridge6 : (q11EdgeS002G009082F04U * q11EdgeS002G009082F04U) = N3.frac (4685820284718955606156242889460893904659321) (98581687391410157710469410639008025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F04U ^ 2) = (q11EdgeS002G009082F04U * q11EdgeS002G009082F04U) := pow_two q11EdgeS002G009082F04U
  have hBridge8 : (q11EdgeS002G009082F04U ^ 2) = N3.frac (4685820284718955606156242889460893904659321) (98581687391410157710469410639008025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((4685820284718955606156242889460893904659321 : Int) * 3943267495656406308418776425560321 + (96832856791563656556250000000000 : Int) * 98581687391410157710469410639008025000000) * (98581687391410157710469410639008025000000 : Int) = (4688241106138744697570149139460893904659321 : Int) * 98581687391410157710469410639008025000000 * 3943267495656406308418776425560321 := rfl
  have hBridge21 : ((q11EdgeS002G009082F04U ^ 2) + (q11EdgeS002G009082Y ^ 2)) = N3.frac (4688241106138744697570149139460893904659321) (98581687391410157710469410639008025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G009082F04LogArgument = N3.frac (4688241106138744697570149139460893904659321) (98581687391410157710469410639008025000000) := rfl
  have hInt23 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4688241106138744697570149139460893904659321 : Int) * 98581687391410157710469410639008025000000 = (4688241106138744697570149139460893904659321 : Int) * 98581687391410157710469410639008025000000 := rfl
  have hBridge26 : ((q11EdgeS002G009082F04U ^ 2) + (q11EdgeS002G009082Y ^ 2)) = q11EdgeS002G009082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G009082F04AtanArgument_exact : q11EdgeS002G009082F04U / q11EdgeS002G009082Y = q11EdgeS002G009082F04AtanArgument := by
  have hBridge1 : q11EdgeS002G009082F04U = N3.frac (2164675561075829119861) (313977208394829445000) := rfl
  have hBridge2 : q11EdgeS002G009082Y = N3.frac (9840368732500000) (62795441678965889) := rfl
  have hInt3 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62795441678965889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49201843662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (9840368732500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2164675561075829119861 : Int) * 62795441678965889 * (49201843662500000000 : Int) = (2164675561075829119861 : Int) * 313977208394829445000 * (9840368732500000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G009082F04U / q11EdgeS002G009082Y) = N3.frac (2164675561075829119861) (49201843662500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G009082F04AtanArgument = N3.frac (2164675561075829119861) (49201843662500000000) := rfl
  have hInt10 : (49201843662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (49201843662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2164675561075829119861 : Int) * 49201843662500000000 = (2164675561075829119861 : Int) * 49201843662500000000 := rfl
  have hBridge13 : (q11EdgeS002G009082F04U / q11EdgeS002G009082Y) = q11EdgeS002G009082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G009082F04LogK : Int := 6
def q11EdgeS002G009082F04LogDown : Rat := ((25531925299 : Rat) / 34359738368)
def q11EdgeS002G009082F04LogUp : Rat := ((817021609569 : Rat) / 1099511627776)
def q11EdgeS002G009082F04LogY : Rat := ((-8827813069 : Rat) / 59891663667)
theorem q11EdgeS002G009082F04LogK_exact : logRed q11EdgeS002G009082F04LogArgument = q11EdgeS002G009082F04LogK := by
  have hBridge1 : q11EdgeS002G009082F04LogArgument = N3.frac (4688241106138744697570149139460893904659321) (98581687391410157710469410639008025000000) := rfl
  have hInt2 : (98581687391410157710469410639008025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-6378471653586290916030152319792569804919 : Int) * 4688241106138744697570149139460893904659321 + (303340445796524954801814490155073228535605 : Int) * 98581687391410157710469410639008025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G009082F04LogArgument.num = (4688241106138744697570149139460893904659321 : Int) ∧ q11EdgeS002G009082F04LogArgument.den = (98581687391410157710469410639008025000000 : Nat) := N3.canonical hInt2 (-6378471653586290916030152319792569804919) (303340445796524954801814490155073228535605) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4688241106138744697570149139460893904659321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4688241106138744697570149139460893904659321 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4688241106138744697570149139460893904659321 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 98581687391410157710469410639008025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (98581687391410157710469410639008025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 98581687391410157710469410639008025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3154613996525125046735021140448256800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4688241106138744697570149139460893904659321 : Int) * 1 * (3154613996525125046735021140448256800000000 : Int) = (4688241106138744697570149139460893904659321 : Int) * 98581687391410157710469410639008025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G009082F04LogArgument / pow2z (5 : Int)) = N3.frac (4688241106138744697570149139460893904659321) (3154613996525125046735021140448256800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3154613996525125046735021140448256800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3154613996525125046735021140448256799999999 rfl
  have hInt41 : (4 : Int) * 3154613996525125046735021140448256800000000 < (4688241106138744697570149139460893904659321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1446267332315733905770362856589654513977962 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G009082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 136 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G009082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G009082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4688241106138744697570149139460893904659321 : Int) - (Nat.log2 98581687391410157710469410639008025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G009082F04LogArgument (5) he hBridge42
theorem q11EdgeS002G009082F04LogDown_exact : rdn (q11EdgeS002G009082F04LogArgument / pow2z q11EdgeS002G009082F04LogK) = q11EdgeS002G009082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G009082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G009082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G009082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082F04LogArgument = N3.frac (4688241106138744697570149139460893904659321) (98581687391410157710469410639008025000000) := rfl
  have hInt10 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6309227993050250093470042280896513600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4688241106138744697570149139460893904659321 : Int) * 1 * (6309227993050250093470042280896513600000000 : Int) = (4688241106138744697570149139460893904659321 : Int) * 98581687391410157710469410639008025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082F04LogArgument / pow2z q11EdgeS002G009082F04LogK) = N3.frac (4688241106138744697570149139460893904659321) (6309227993050250093470042280896513600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6309227993050250093470042280896513600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (817021609568 : Int) * 6309227993050250093470042280896513600000000 ≤ (4688241106138744697570149139460893904659321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3568319254807121548649572696404458640900096 rfl
  have hInt18 : (4688241106138744697570149139460893904659321 : Int) * 1099511627776 < ((817021609568 : Int)+1) * 6309227993050250093470042280896513600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2740908738243128544820469584492054959099903 rfl
  have hBridge19 : (rdn (q11EdgeS002G009082F04LogArgument / pow2z q11EdgeS002G009082F04LogK)) = N3.frac (817021609568) 1099511627776 := root129_rdn_cert (817021609568 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G009082F04LogDown = N3.frac (25531925299) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (817021609568 : Int) * 34359738368 = (25531925299 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G009082F04LogArgument / pow2z q11EdgeS002G009082F04LogK)) = q11EdgeS002G009082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G009082F04LogUp_exact : rup (q11EdgeS002G009082F04LogArgument / pow2z q11EdgeS002G009082F04LogK) = q11EdgeS002G009082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G009082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G009082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G009082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082F04LogArgument = N3.frac (4688241106138744697570149139460893904659321) (98581687391410157710469410639008025000000) := rfl
  have hInt10 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6309227993050250093470042280896513600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4688241106138744697570149139460893904659321 : Int) * 1 * (6309227993050250093470042280896513600000000 : Int) = (4688241106138744697570149139460893904659321 : Int) * 98581687391410157710469410639008025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082F04LogArgument / pow2z q11EdgeS002G009082F04LogK) = N3.frac (4688241106138744697570149139460893904659321) (6309227993050250093470042280896513600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6309227993050250093470042280896513600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((817021609569 : Int)-1) * 6309227993050250093470042280896513600000000 < (4688241106138744697570149139460893904659321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3568319254807121548649572696404458640900095 rfl
  have hInt18 : (4688241106138744697570149139460893904659321 : Int) * 1099511627776 ≤ (817021609569 : Int) * 6309227993050250093470042280896513600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2740908738243128544820469584492054959099904 rfl
  have hBridge19 : (rup (q11EdgeS002G009082F04LogArgument / pow2z q11EdgeS002G009082F04LogK)) = N3.frac (817021609569) 1099511627776 := root129_rup_cert (817021609569 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G009082F04LogUp = N3.frac (817021609569) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (817021609569 : Int) * 1099511627776 = (817021609569 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G009082F04LogArgument / pow2z q11EdgeS002G009082F04LogK)) = q11EdgeS002G009082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G009082F04LogY_exact : logCoordinate q11EdgeS002G009082F04LogDown = q11EdgeS002G009082F04LogY := by
  have hBridge1 : q11EdgeS002G009082F04LogDown = N3.frac (25531925299) (34359738368) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((25531925299 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-8827813069 : Int) * 34359738368 * 1 := rfl
  have hBridge7 : (q11EdgeS002G009082F04LogDown - (1 : Rat)) = N3.frac (-8827813069) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((25531925299 : Int) * 1 + (1 : Int) * 34359738368) * (34359738368 : Int) = (59891663667 : Int) * 34359738368 * 1 := rfl
  have hBridge13 : (q11EdgeS002G009082F04LogDown + (1 : Rat)) = N3.frac (59891663667) (34359738368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (59891663667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (59891663667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-8827813069 : Int) * 34359738368 * (59891663667 : Int) = (-8827813069 : Int) * 34359738368 * (59891663667 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G009082F04LogDown - (1 : Rat)) / (q11EdgeS002G009082F04LogDown + (1 : Rat))) = N3.frac (-8827813069) (59891663667) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G009082F04LogDown = ((q11EdgeS002G009082F04LogDown - (1 : Rat)) / (q11EdgeS002G009082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G009082F04LogDown = N3.frac (-8827813069) (59891663667) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G009082F04LogY = N3.frac (-8827813069) (59891663667) := rfl
  have hInt23 : (59891663667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (59891663667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-8827813069 : Int) * 59891663667 = (-8827813069 : Int) * 59891663667 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G009082F04LogDown = q11EdgeS002G009082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G009082F04LogH0 : Rat := ((8529741331283524172515274673114255025528882047810046147607569195358893124065857907136360632655586476196556804 : Rat) / 8467607831725337282190542298225284159789001315795951214198791873922674498800624887195563585841924578858613995)
def q11EdgeS002G009082F04LogH1 : Rat := ((797295950982145722105383513351303481181727421783845704945401386814681024395967625600369 : Rat) / 2360630324868632183766018505345196737975821049454749190446464496880383098928213009715955)
def q11EdgeS002G009082F04LogH2 : Rat := ((133698679731836198495426242767252867459473094682129411446703718944 : Rat) / 658105056520305420656536534164419638082013415694307569691407153595)
def q11EdgeS002G009082F04LogH3 : Rat := ((5332120793863354541740691159277504626569445 : Rat) / 36693781390078203110448749577871650912354471)
def q11EdgeS002G009082F04LogH4 : Rat := ((495783922185708537588 : Rat) / 4384125016090169639531)
def q11EdgeS002G009082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G009082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G009082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G009082F04LogP1 : Rat := ((77930283581207198761 : Rat) / 3587011376801047886889)
def q11EdgeS002G009082F04LogP2 : Rat := ((6073129099047372299965766617608559935121 : Rat) / 12866650617300149142624886215617332138098321)
def q11EdgeS002G009082F04LogP3 : Rat := ((473280672914043105113932050923156890982598145949852311585081 : Rat) / 46152822145579860669419445253089169423933408373367024367968813369)
def q11EdgeS002G009082F04LogP4 : Rat := ((36882897053695947987819552033286748838817642264057023655295440505948475729284641 : Rat) / 165550698107670308991383115959273537468434203468255138031310497183819074470290263019041)
def q11EdgeS002G009082F04LogP5 : Rat := ((2874294626690996701413020374704218142771453367500895941194052721099603737319629596698725770031529801 : Rat) / 593832237549569108101674394940474473543644248120755020216538650898473276539264602478649913812290814621253449)
def q11EdgeS002G009082F04LogP6 : Rat := ((223994595353969454886051593252818463633970975941518196212739891611362157980426683760575957393324614373011801286701776561 : Rat) / 2130082992001526813714528832736717463668447660477295839899324142364213025490352919213049086619665785863680784190935324189953130161)
theorem q11EdgeS002G009082F04LogH6_exact : hsum (q11EdgeS002G009082F04LogY ^ 2) 6 0 = q11EdgeS002G009082F04LogH6 := by
  have hBridge1 : q11EdgeS002G009082F04LogY = N3.frac (-8827813069) (59891663667) := rfl
  have hInt2 : (59891663667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (59891663667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3587011376801047886889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8827813069 : Int) * (-8827813069 : Int) * (3587011376801047886889 : Int) = (77930283581207198761 : Int) * 59891663667 * 59891663667 := rfl
  have hBridge6 : (q11EdgeS002G009082F04LogY * q11EdgeS002G009082F04LogY) = N3.frac (77930283581207198761) (3587011376801047886889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F04LogY ^ 2) = (q11EdgeS002G009082F04LogY * q11EdgeS002G009082F04LogY) := pow_two q11EdgeS002G009082F04LogY
  have hBridge8 : (q11EdgeS002G009082F04LogY ^ 2) = N3.frac (77930283581207198761) (3587011376801047886889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G009082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G009082F04LogH5_exact : hsum (q11EdgeS002G009082F04LogY ^ 2) 5 1 = q11EdgeS002G009082F04LogH5 := by
  have hBridge1 : q11EdgeS002G009082F04LogY = N3.frac (-8827813069) (59891663667) := rfl
  have hInt2 : (59891663667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (59891663667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3587011376801047886889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8827813069 : Int) * (-8827813069 : Int) * (3587011376801047886889 : Int) = (77930283581207198761 : Int) * 59891663667 * 59891663667 := rfl
  have hBridge6 : (q11EdgeS002G009082F04LogY * q11EdgeS002G009082F04LogY) = N3.frac (77930283581207198761) (3587011376801047886889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F04LogY ^ 2) = (q11EdgeS002G009082F04LogY * q11EdgeS002G009082F04LogY) := pow_two q11EdgeS002G009082F04LogY
  have hBridge8 : (q11EdgeS002G009082F04LogY ^ 2) = N3.frac (77930283581207198761) (3587011376801047886889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3587011376801047886889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77930283581207198761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3587011376801047886889 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G009082F04LogY ^ 2) * q11EdgeS002G009082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G009082F04LogY ^ 2) * q11EdgeS002G009082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G009082F04LogY ^ 2) * q11EdgeS002G009082F04LogH6)) = q11EdgeS002G009082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082F04LogY ^ 2) 5 0 q11EdgeS002G009082F04LogH6 q11EdgeS002G009082F04LogH5 q11EdgeS002G009082F04LogH6_exact hBridge32
theorem q11EdgeS002G009082F04LogH4_exact : hsum (q11EdgeS002G009082F04LogY ^ 2) 4 2 = q11EdgeS002G009082F04LogH4 := by
  have hBridge1 : q11EdgeS002G009082F04LogY = N3.frac (-8827813069) (59891663667) := rfl
  have hInt2 : (59891663667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (59891663667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3587011376801047886889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8827813069 : Int) * (-8827813069 : Int) * (3587011376801047886889 : Int) = (77930283581207198761 : Int) * 59891663667 * 59891663667 := rfl
  have hBridge6 : (q11EdgeS002G009082F04LogY * q11EdgeS002G009082F04LogY) = N3.frac (77930283581207198761) (3587011376801047886889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F04LogY ^ 2) = (q11EdgeS002G009082F04LogY * q11EdgeS002G009082F04LogY) := pow_two q11EdgeS002G009082F04LogY
  have hBridge8 : (q11EdgeS002G009082F04LogY ^ 2) = N3.frac (77930283581207198761) (3587011376801047886889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082F04LogH4 = N3.frac (495783922185708537588) (4384125016090169639531) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3587011376801047886889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39457125144811526755779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77930283581207198761 : Int) * (1 : Int) * (39457125144811526755779 : Int) = (77930283581207198761 : Int) * 3587011376801047886889 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G009082F04LogY ^ 2) * q11EdgeS002G009082F04LogH5) = N3.frac (77930283581207198761) (39457125144811526755779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39457125144811526755779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4384125016090169639531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39457125144811526755779 + (77930283581207198761 : Int) * 9) * (4384125016090169639531 : Int) = (495783922185708537588 : Int) * 9 * 39457125144811526755779 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G009082F04LogY ^ 2) * q11EdgeS002G009082F04LogH5)) = N3.frac (495783922185708537588) (4384125016090169639531) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4384125016090169639531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4384125016090169639531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (495783922185708537588 : Int) * 4384125016090169639531 = (495783922185708537588 : Int) * 4384125016090169639531 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G009082F04LogY ^ 2) * q11EdgeS002G009082F04LogH5)) = q11EdgeS002G009082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082F04LogY ^ 2) 4 1 q11EdgeS002G009082F04LogH5 q11EdgeS002G009082F04LogH4 q11EdgeS002G009082F04LogH5_exact hBridge32
theorem q11EdgeS002G009082F04LogH3_exact : hsum (q11EdgeS002G009082F04LogY ^ 2) 3 3 = q11EdgeS002G009082F04LogH3 := by
  have hBridge1 : q11EdgeS002G009082F04LogY = N3.frac (-8827813069) (59891663667) := rfl
  have hInt2 : (59891663667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (59891663667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3587011376801047886889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8827813069 : Int) * (-8827813069 : Int) * (3587011376801047886889 : Int) = (77930283581207198761 : Int) * 59891663667 * 59891663667 := rfl
  have hBridge6 : (q11EdgeS002G009082F04LogY * q11EdgeS002G009082F04LogY) = N3.frac (77930283581207198761) (3587011376801047886889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F04LogY ^ 2) = (q11EdgeS002G009082F04LogY * q11EdgeS002G009082F04LogY) := pow_two q11EdgeS002G009082F04LogY
  have hBridge8 : (q11EdgeS002G009082F04LogY ^ 2) = N3.frac (77930283581207198761) (3587011376801047886889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082F04LogH3 = N3.frac (5332120793863354541740691159277504626569445) (36693781390078203110448749577871650912354471) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082F04LogH4 = N3.frac (495783922185708537588) (4384125016090169639531) := rfl
  have hInt19 : (3587011376801047886889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4384125016090169639531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5241968770011171872921249939695950130336353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77930283581207198761 : Int) * (495783922185708537588 : Int) * (5241968770011171872921249939695950130336353 : Int) = (12878860550311809831348745654507785176156 : Int) * 3587011376801047886889 * 4384125016090169639531 := rfl
  have hBridge23 : ((q11EdgeS002G009082F04LogY ^ 2) * q11EdgeS002G009082F04LogH4) = N3.frac (12878860550311809831348745654507785176156) (5241968770011171872921249939695950130336353) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5241968770011171872921249939695950130336353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (36693781390078203110448749577871650912354471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5241968770011171872921249939695950130336353 + (12878860550311809831348745654507785176156 : Int) * 7) * (36693781390078203110448749577871650912354471 : Int) = (5332120793863354541740691159277504626569445 : Int) * 7 * 5241968770011171872921249939695950130336353 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G009082F04LogY ^ 2) * q11EdgeS002G009082F04LogH4)) = N3.frac (5332120793863354541740691159277504626569445) (36693781390078203110448749577871650912354471) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (36693781390078203110448749577871650912354471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36693781390078203110448749577871650912354471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5332120793863354541740691159277504626569445 : Int) * 36693781390078203110448749577871650912354471 = (5332120793863354541740691159277504626569445 : Int) * 36693781390078203110448749577871650912354471 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G009082F04LogY ^ 2) * q11EdgeS002G009082F04LogH4)) = q11EdgeS002G009082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082F04LogY ^ 2) 3 2 q11EdgeS002G009082F04LogH4 q11EdgeS002G009082F04LogH3 q11EdgeS002G009082F04LogH4_exact hBridge32
theorem q11EdgeS002G009082F04LogH2_exact : hsum (q11EdgeS002G009082F04LogY ^ 2) 2 4 = q11EdgeS002G009082F04LogH2 := by
  have hBridge1 : q11EdgeS002G009082F04LogY = N3.frac (-8827813069) (59891663667) := rfl
  have hInt2 : (59891663667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (59891663667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3587011376801047886889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8827813069 : Int) * (-8827813069 : Int) * (3587011376801047886889 : Int) = (77930283581207198761 : Int) * 59891663667 * 59891663667 := rfl
  have hBridge6 : (q11EdgeS002G009082F04LogY * q11EdgeS002G009082F04LogY) = N3.frac (77930283581207198761) (3587011376801047886889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F04LogY ^ 2) = (q11EdgeS002G009082F04LogY * q11EdgeS002G009082F04LogY) := pow_two q11EdgeS002G009082F04LogY
  have hBridge8 : (q11EdgeS002G009082F04LogY ^ 2) = N3.frac (77930283581207198761) (3587011376801047886889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082F04LogH2 = N3.frac (133698679731836198495426242767252867459473094682129411446703718944) (658105056520305420656536534164419638082013415694307569691407153595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082F04LogH3 = N3.frac (5332120793863354541740691159277504626569445) (36693781390078203110448749577871650912354471) := rfl
  have hInt19 : (3587011376801047886889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (36693781390078203110448749577871650912354471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (131621011304061084131307306832883927616402683138861513938281430719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77930283581207198761 : Int) * (5332120793863354541740691159277504626569445 : Int) * (131621011304061084131307306832883927616402683138861513938281430719 : Int) = (415533685555022872823787186873787968614082308653579501684457645 : Int) * 3587011376801047886889 * 36693781390078203110448749577871650912354471 := rfl
  have hBridge23 : ((q11EdgeS002G009082F04LogY ^ 2) * q11EdgeS002G009082F04LogH3) = N3.frac (415533685555022872823787186873787968614082308653579501684457645) (131621011304061084131307306832883927616402683138861513938281430719) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (131621011304061084131307306832883927616402683138861513938281430719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (658105056520305420656536534164419638082013415694307569691407153595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 131621011304061084131307306832883927616402683138861513938281430719 + (415533685555022872823787186873787968614082308653579501684457645 : Int) * 5) * (658105056520305420656536534164419638082013415694307569691407153595 : Int) = (133698679731836198495426242767252867459473094682129411446703718944 : Int) * 5 * 131621011304061084131307306832883927616402683138861513938281430719 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G009082F04LogY ^ 2) * q11EdgeS002G009082F04LogH3)) = N3.frac (133698679731836198495426242767252867459473094682129411446703718944) (658105056520305420656536534164419638082013415694307569691407153595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (658105056520305420656536534164419638082013415694307569691407153595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (658105056520305420656536534164419638082013415694307569691407153595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (133698679731836198495426242767252867459473094682129411446703718944 : Int) * 658105056520305420656536534164419638082013415694307569691407153595 = (133698679731836198495426242767252867459473094682129411446703718944 : Int) * 658105056520305420656536534164419638082013415694307569691407153595 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G009082F04LogY ^ 2) * q11EdgeS002G009082F04LogH3)) = q11EdgeS002G009082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082F04LogY ^ 2) 2 3 q11EdgeS002G009082F04LogH3 q11EdgeS002G009082F04LogH2 q11EdgeS002G009082F04LogH3_exact hBridge32
theorem q11EdgeS002G009082F04LogH1_exact : hsum (q11EdgeS002G009082F04LogY ^ 2) 1 5 = q11EdgeS002G009082F04LogH1 := by
  have hBridge1 : q11EdgeS002G009082F04LogY = N3.frac (-8827813069) (59891663667) := rfl
  have hInt2 : (59891663667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (59891663667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3587011376801047886889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8827813069 : Int) * (-8827813069 : Int) * (3587011376801047886889 : Int) = (77930283581207198761 : Int) * 59891663667 * 59891663667 := rfl
  have hBridge6 : (q11EdgeS002G009082F04LogY * q11EdgeS002G009082F04LogY) = N3.frac (77930283581207198761) (3587011376801047886889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F04LogY ^ 2) = (q11EdgeS002G009082F04LogY * q11EdgeS002G009082F04LogY) := pow_two q11EdgeS002G009082F04LogY
  have hBridge8 : (q11EdgeS002G009082F04LogY ^ 2) = N3.frac (77930283581207198761) (3587011376801047886889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082F04LogH1 = N3.frac (797295950982145722105383513351303481181727421783845704945401386814681024395967625600369) (2360630324868632183766018505345196737975821049454749190446464496880383098928213009715955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082F04LogH2 = N3.frac (133698679731836198495426242767252867459473094682129411446703718944) (658105056520305420656536534164419638082013415694307569691407153595) := rfl
  have hInt19 : (3587011376801047886889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (658105056520305420656536534164419638082013415694307569691407153595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2360630324868632183766018505345196737975821049454749190446464496880383098928213009715955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77930283581207198761 : Int) * (133698679731836198495426242767252867459473094682129411446703718944 : Int) * (2360630324868632183766018505345196737975821049454749190446464496880383098928213009715955 : Int) = (10419176025934994183377344902904568523120405298929308129913221187886658086563289028384 : Int) * 3587011376801047886889 * 658105056520305420656536534164419638082013415694307569691407153595 := rfl
  have hBridge23 : ((q11EdgeS002G009082F04LogY ^ 2) * q11EdgeS002G009082F04LogH2) = N3.frac (10419176025934994183377344902904568523120405298929308129913221187886658086563289028384) (2360630324868632183766018505345196737975821049454749190446464496880383098928213009715955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2360630324868632183766018505345196737975821049454749190446464496880383098928213009715955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2360630324868632183766018505345196737975821049454749190446464496880383098928213009715955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2360630324868632183766018505345196737975821049454749190446464496880383098928213009715955 + (10419176025934994183377344902904568523120405298929308129913221187886658086563289028384 : Int) * 3) * (2360630324868632183766018505345196737975821049454749190446464496880383098928213009715955 : Int) = (797295950982145722105383513351303481181727421783845704945401386814681024395967625600369 : Int) * 3 * 2360630324868632183766018505345196737975821049454749190446464496880383098928213009715955 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G009082F04LogY ^ 2) * q11EdgeS002G009082F04LogH2)) = N3.frac (797295950982145722105383513351303481181727421783845704945401386814681024395967625600369) (2360630324868632183766018505345196737975821049454749190446464496880383098928213009715955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2360630324868632183766018505345196737975821049454749190446464496880383098928213009715955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2360630324868632183766018505345196737975821049454749190446464496880383098928213009715955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (797295950982145722105383513351303481181727421783845704945401386814681024395967625600369 : Int) * 2360630324868632183766018505345196737975821049454749190446464496880383098928213009715955 = (797295950982145722105383513351303481181727421783845704945401386814681024395967625600369 : Int) * 2360630324868632183766018505345196737975821049454749190446464496880383098928213009715955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G009082F04LogY ^ 2) * q11EdgeS002G009082F04LogH2)) = q11EdgeS002G009082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082F04LogY ^ 2) 1 4 q11EdgeS002G009082F04LogH2 q11EdgeS002G009082F04LogH1 q11EdgeS002G009082F04LogH2_exact hBridge32
theorem q11EdgeS002G009082F04LogH0_exact : hsum (q11EdgeS002G009082F04LogY ^ 2) 0 6 = q11EdgeS002G009082F04LogH0 := by
  have hBridge1 : q11EdgeS002G009082F04LogY = N3.frac (-8827813069) (59891663667) := rfl
  have hInt2 : (59891663667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (59891663667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3587011376801047886889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8827813069 : Int) * (-8827813069 : Int) * (3587011376801047886889 : Int) = (77930283581207198761 : Int) * 59891663667 * 59891663667 := rfl
  have hBridge6 : (q11EdgeS002G009082F04LogY * q11EdgeS002G009082F04LogY) = N3.frac (77930283581207198761) (3587011376801047886889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F04LogY ^ 2) = (q11EdgeS002G009082F04LogY * q11EdgeS002G009082F04LogY) := pow_two q11EdgeS002G009082F04LogY
  have hBridge8 : (q11EdgeS002G009082F04LogY ^ 2) = N3.frac (77930283581207198761) (3587011376801047886889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082F04LogH0 = N3.frac (8529741331283524172515274673114255025528882047810046147607569195358893124065857907136360632655586476196556804) (8467607831725337282190542298225284159789001315795951214198791873922674498800624887195563585841924578858613995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082F04LogH1 = N3.frac (797295950982145722105383513351303481181727421783845704945401386814681024395967625600369) (2360630324868632183766018505345196737975821049454749190446464496880383098928213009715955) := rfl
  have hInt19 : (3587011376801047886889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2360630324868632183766018505345196737975821049454749190446464496880383098928213009715955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8467607831725337282190542298225284159789001315795951214198791873922674498800624887195563585841924578858613995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77930283581207198761 : Int) * (797295950982145722105383513351303481181727421783845704945401386814681024395967625600369 : Int) * (8467607831725337282190542298225284159789001315795951214198791873922674498800624887195563585841924578858613995 : Int) = (62133499558186890324732374888970865739880732014094933408777321436218625265233019940797046813661897337942809 : Int) * 3587011376801047886889 * 2360630324868632183766018505345196737975821049454749190446464496880383098928213009715955 := rfl
  have hBridge23 : ((q11EdgeS002G009082F04LogY ^ 2) * q11EdgeS002G009082F04LogH1) = N3.frac (62133499558186890324732374888970865739880732014094933408777321436218625265233019940797046813661897337942809) (8467607831725337282190542298225284159789001315795951214198791873922674498800624887195563585841924578858613995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8467607831725337282190542298225284159789001315795951214198791873922674498800624887195563585841924578858613995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8467607831725337282190542298225284159789001315795951214198791873922674498800624887195563585841924578858613995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8467607831725337282190542298225284159789001315795951214198791873922674498800624887195563585841924578858613995 + (62133499558186890324732374888970865739880732014094933408777321436218625265233019940797046813661897337942809 : Int) * 1) * (8467607831725337282190542298225284159789001315795951214198791873922674498800624887195563585841924578858613995 : Int) = (8529741331283524172515274673114255025528882047810046147607569195358893124065857907136360632655586476196556804 : Int) * 1 * 8467607831725337282190542298225284159789001315795951214198791873922674498800624887195563585841924578858613995 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G009082F04LogY ^ 2) * q11EdgeS002G009082F04LogH1)) = N3.frac (8529741331283524172515274673114255025528882047810046147607569195358893124065857907136360632655586476196556804) (8467607831725337282190542298225284159789001315795951214198791873922674498800624887195563585841924578858613995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8467607831725337282190542298225284159789001315795951214198791873922674498800624887195563585841924578858613995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8467607831725337282190542298225284159789001315795951214198791873922674498800624887195563585841924578858613995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8529741331283524172515274673114255025528882047810046147607569195358893124065857907136360632655586476196556804 : Int) * 8467607831725337282190542298225284159789001315795951214198791873922674498800624887195563585841924578858613995 = (8529741331283524172515274673114255025528882047810046147607569195358893124065857907136360632655586476196556804 : Int) * 8467607831725337282190542298225284159789001315795951214198791873922674498800624887195563585841924578858613995 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G009082F04LogY ^ 2) * q11EdgeS002G009082F04LogH1)) = q11EdgeS002G009082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082F04LogY ^ 2) 0 5 q11EdgeS002G009082F04LogH1 q11EdgeS002G009082F04LogH0 q11EdgeS002G009082F04LogH1_exact hBridge32
theorem q11EdgeS002G009082F04LogP0_exact : (q11EdgeS002G009082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G009082F04LogP0 := by
  have hBridge1 : q11EdgeS002G009082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G009082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G009082F04LogP1_exact : (q11EdgeS002G009082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G009082F04LogP1 := by
  have hBridge1 : q11EdgeS002G009082F04LogP1 = N3.frac (77930283581207198761) (3587011376801047886889) := rfl
  have hBridge2 : q11EdgeS002G009082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G009082F04LogY = N3.frac (-8827813069) (59891663667) := rfl
  have hInt4 : (59891663667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59891663667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3587011376801047886889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8827813069 : Int) * (-8827813069 : Int) * (3587011376801047886889 : Int) = (77930283581207198761 : Int) * 59891663667 * 59891663667 := rfl
  have hBridge8 : (q11EdgeS002G009082F04LogY * q11EdgeS002G009082F04LogY) = N3.frac (77930283581207198761) (3587011376801047886889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082F04LogY ^ 2) = (q11EdgeS002G009082F04LogY * q11EdgeS002G009082F04LogY) := pow_two q11EdgeS002G009082F04LogY
  have hBridge10 : (q11EdgeS002G009082F04LogY ^ 2) = N3.frac (77930283581207198761) (3587011376801047886889) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3587011376801047886889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3587011376801047886889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (77930283581207198761 : Int) * (3587011376801047886889 : Int) = (77930283581207198761 : Int) * 1 * 3587011376801047886889 := rfl
  have hBridge15 : (q11EdgeS002G009082F04LogP0 * (q11EdgeS002G009082F04LogY ^ 2)) = N3.frac (77930283581207198761) (3587011376801047886889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3587011376801047886889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3587011376801047886889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (77930283581207198761 : Int) * 3587011376801047886889 = (77930283581207198761 : Int) * 3587011376801047886889 := rfl
  have hBridge19 : (q11EdgeS002G009082F04LogP0 * (q11EdgeS002G009082F04LogY ^ 2)) = q11EdgeS002G009082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082F04LogY ^ 2) 0 q11EdgeS002G009082F04LogP0 q11EdgeS002G009082F04LogP1 q11EdgeS002G009082F04LogP0_exact hBridge19
theorem q11EdgeS002G009082F04LogP2_exact : (q11EdgeS002G009082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G009082F04LogP2 := by
  have hBridge1 : q11EdgeS002G009082F04LogP2 = N3.frac (6073129099047372299965766617608559935121) (12866650617300149142624886215617332138098321) := rfl
  have hBridge2 : q11EdgeS002G009082F04LogP1 = N3.frac (77930283581207198761) (3587011376801047886889) := rfl
  have hBridge3 : q11EdgeS002G009082F04LogY = N3.frac (-8827813069) (59891663667) := rfl
  have hInt4 : (59891663667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59891663667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3587011376801047886889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8827813069 : Int) * (-8827813069 : Int) * (3587011376801047886889 : Int) = (77930283581207198761 : Int) * 59891663667 * 59891663667 := rfl
  have hBridge8 : (q11EdgeS002G009082F04LogY * q11EdgeS002G009082F04LogY) = N3.frac (77930283581207198761) (3587011376801047886889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082F04LogY ^ 2) = (q11EdgeS002G009082F04LogY * q11EdgeS002G009082F04LogY) := pow_two q11EdgeS002G009082F04LogY
  have hBridge10 : (q11EdgeS002G009082F04LogY ^ 2) = N3.frac (77930283581207198761) (3587011376801047886889) := hBridge9.trans hBridge8
  have hInt11 : (3587011376801047886889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3587011376801047886889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12866650617300149142624886215617332138098321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (77930283581207198761 : Int) * (77930283581207198761 : Int) * (12866650617300149142624886215617332138098321 : Int) = (6073129099047372299965766617608559935121 : Int) * 3587011376801047886889 * 3587011376801047886889 := rfl
  have hBridge15 : (q11EdgeS002G009082F04LogP1 * (q11EdgeS002G009082F04LogY ^ 2)) = N3.frac (6073129099047372299965766617608559935121) (12866650617300149142624886215617332138098321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12866650617300149142624886215617332138098321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12866650617300149142624886215617332138098321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6073129099047372299965766617608559935121 : Int) * 12866650617300149142624886215617332138098321 = (6073129099047372299965766617608559935121 : Int) * 12866650617300149142624886215617332138098321 := rfl
  have hBridge19 : (q11EdgeS002G009082F04LogP1 * (q11EdgeS002G009082F04LogY ^ 2)) = q11EdgeS002G009082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082F04LogY ^ 2) 1 q11EdgeS002G009082F04LogP1 q11EdgeS002G009082F04LogP2 q11EdgeS002G009082F04LogP1_exact hBridge19
theorem q11EdgeS002G009082F04LogP3_exact : (q11EdgeS002G009082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G009082F04LogP3 := by
  have hBridge1 : q11EdgeS002G009082F04LogP3 = N3.frac (473280672914043105113932050923156890982598145949852311585081) (46152822145579860669419445253089169423933408373367024367968813369) := rfl
  have hBridge2 : q11EdgeS002G009082F04LogP2 = N3.frac (6073129099047372299965766617608559935121) (12866650617300149142624886215617332138098321) := rfl
  have hBridge3 : q11EdgeS002G009082F04LogY = N3.frac (-8827813069) (59891663667) := rfl
  have hInt4 : (59891663667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59891663667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3587011376801047886889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8827813069 : Int) * (-8827813069 : Int) * (3587011376801047886889 : Int) = (77930283581207198761 : Int) * 59891663667 * 59891663667 := rfl
  have hBridge8 : (q11EdgeS002G009082F04LogY * q11EdgeS002G009082F04LogY) = N3.frac (77930283581207198761) (3587011376801047886889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082F04LogY ^ 2) = (q11EdgeS002G009082F04LogY * q11EdgeS002G009082F04LogY) := pow_two q11EdgeS002G009082F04LogY
  have hBridge10 : (q11EdgeS002G009082F04LogY ^ 2) = N3.frac (77930283581207198761) (3587011376801047886889) := hBridge9.trans hBridge8
  have hInt11 : (12866650617300149142624886215617332138098321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3587011376801047886889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (46152822145579860669419445253089169423933408373367024367968813369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6073129099047372299965766617608559935121 : Int) * (77930283581207198761 : Int) * (46152822145579860669419445253089169423933408373367024367968813369 : Int) = (473280672914043105113932050923156890982598145949852311585081 : Int) * 12866650617300149142624886215617332138098321 * 3587011376801047886889 := rfl
  have hBridge15 : (q11EdgeS002G009082F04LogP2 * (q11EdgeS002G009082F04LogY ^ 2)) = N3.frac (473280672914043105113932050923156890982598145949852311585081) (46152822145579860669419445253089169423933408373367024367968813369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46152822145579860669419445253089169423933408373367024367968813369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (46152822145579860669419445253089169423933408373367024367968813369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (473280672914043105113932050923156890982598145949852311585081 : Int) * 46152822145579860669419445253089169423933408373367024367968813369 = (473280672914043105113932050923156890982598145949852311585081 : Int) * 46152822145579860669419445253089169423933408373367024367968813369 := rfl
  have hBridge19 : (q11EdgeS002G009082F04LogP2 * (q11EdgeS002G009082F04LogY ^ 2)) = q11EdgeS002G009082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082F04LogY ^ 2) 2 q11EdgeS002G009082F04LogP2 q11EdgeS002G009082F04LogP3 q11EdgeS002G009082F04LogP2_exact hBridge19
theorem q11EdgeS002G009082F04LogP4_exact : (q11EdgeS002G009082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G009082F04LogP4 := by
  have hBridge1 : q11EdgeS002G009082F04LogP4 = N3.frac (36882897053695947987819552033286748838817642264057023655295440505948475729284641) (165550698107670308991383115959273537468434203468255138031310497183819074470290263019041) := rfl
  have hBridge2 : q11EdgeS002G009082F04LogP3 = N3.frac (473280672914043105113932050923156890982598145949852311585081) (46152822145579860669419445253089169423933408373367024367968813369) := rfl
  have hBridge3 : q11EdgeS002G009082F04LogY = N3.frac (-8827813069) (59891663667) := rfl
  have hInt4 : (59891663667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59891663667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3587011376801047886889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8827813069 : Int) * (-8827813069 : Int) * (3587011376801047886889 : Int) = (77930283581207198761 : Int) * 59891663667 * 59891663667 := rfl
  have hBridge8 : (q11EdgeS002G009082F04LogY * q11EdgeS002G009082F04LogY) = N3.frac (77930283581207198761) (3587011376801047886889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082F04LogY ^ 2) = (q11EdgeS002G009082F04LogY * q11EdgeS002G009082F04LogY) := pow_two q11EdgeS002G009082F04LogY
  have hBridge10 : (q11EdgeS002G009082F04LogY ^ 2) = N3.frac (77930283581207198761) (3587011376801047886889) := hBridge9.trans hBridge8
  have hInt11 : (46152822145579860669419445253089169423933408373367024367968813369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3587011376801047886889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (165550698107670308991383115959273537468434203468255138031310497183819074470290263019041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (473280672914043105113932050923156890982598145949852311585081 : Int) * (77930283581207198761 : Int) * (165550698107670308991383115959273537468434203468255138031310497183819074470290263019041 : Int) = (36882897053695947987819552033286748838817642264057023655295440505948475729284641 : Int) * 46152822145579860669419445253089169423933408373367024367968813369 * 3587011376801047886889 := rfl
  have hBridge15 : (q11EdgeS002G009082F04LogP3 * (q11EdgeS002G009082F04LogY ^ 2)) = N3.frac (36882897053695947987819552033286748838817642264057023655295440505948475729284641) (165550698107670308991383115959273537468434203468255138031310497183819074470290263019041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (165550698107670308991383115959273537468434203468255138031310497183819074470290263019041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (165550698107670308991383115959273537468434203468255138031310497183819074470290263019041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36882897053695947987819552033286748838817642264057023655295440505948475729284641 : Int) * 165550698107670308991383115959273537468434203468255138031310497183819074470290263019041 = (36882897053695947987819552033286748838817642264057023655295440505948475729284641 : Int) * 165550698107670308991383115959273537468434203468255138031310497183819074470290263019041 := rfl
  have hBridge19 : (q11EdgeS002G009082F04LogP3 * (q11EdgeS002G009082F04LogY ^ 2)) = q11EdgeS002G009082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082F04LogY ^ 2) 3 q11EdgeS002G009082F04LogP3 q11EdgeS002G009082F04LogP4 q11EdgeS002G009082F04LogP3_exact hBridge19
theorem q11EdgeS002G009082F04LogP5_exact : (q11EdgeS002G009082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G009082F04LogP5 := by
  have hBridge1 : q11EdgeS002G009082F04LogP5 = N3.frac (2874294626690996701413020374704218142771453367500895941194052721099603737319629596698725770031529801) (593832237549569108101674394940474473543644248120755020216538650898473276539264602478649913812290814621253449) := rfl
  have hBridge2 : q11EdgeS002G009082F04LogP4 = N3.frac (36882897053695947987819552033286748838817642264057023655295440505948475729284641) (165550698107670308991383115959273537468434203468255138031310497183819074470290263019041) := rfl
  have hBridge3 : q11EdgeS002G009082F04LogY = N3.frac (-8827813069) (59891663667) := rfl
  have hInt4 : (59891663667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59891663667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3587011376801047886889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8827813069 : Int) * (-8827813069 : Int) * (3587011376801047886889 : Int) = (77930283581207198761 : Int) * 59891663667 * 59891663667 := rfl
  have hBridge8 : (q11EdgeS002G009082F04LogY * q11EdgeS002G009082F04LogY) = N3.frac (77930283581207198761) (3587011376801047886889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082F04LogY ^ 2) = (q11EdgeS002G009082F04LogY * q11EdgeS002G009082F04LogY) := pow_two q11EdgeS002G009082F04LogY
  have hBridge10 : (q11EdgeS002G009082F04LogY ^ 2) = N3.frac (77930283581207198761) (3587011376801047886889) := hBridge9.trans hBridge8
  have hInt11 : (165550698107670308991383115959273537468434203468255138031310497183819074470290263019041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3587011376801047886889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (593832237549569108101674394940474473543644248120755020216538650898473276539264602478649913812290814621253449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36882897053695947987819552033286748838817642264057023655295440505948475729284641 : Int) * (77930283581207198761 : Int) * (593832237549569108101674394940474473543644248120755020216538650898473276539264602478649913812290814621253449 : Int) = (2874294626690996701413020374704218142771453367500895941194052721099603737319629596698725770031529801 : Int) * 165550698107670308991383115959273537468434203468255138031310497183819074470290263019041 * 3587011376801047886889 := rfl
  have hBridge15 : (q11EdgeS002G009082F04LogP4 * (q11EdgeS002G009082F04LogY ^ 2)) = N3.frac (2874294626690996701413020374704218142771453367500895941194052721099603737319629596698725770031529801) (593832237549569108101674394940474473543644248120755020216538650898473276539264602478649913812290814621253449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (593832237549569108101674394940474473543644248120755020216538650898473276539264602478649913812290814621253449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (593832237549569108101674394940474473543644248120755020216538650898473276539264602478649913812290814621253449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2874294626690996701413020374704218142771453367500895941194052721099603737319629596698725770031529801 : Int) * 593832237549569108101674394940474473543644248120755020216538650898473276539264602478649913812290814621253449 = (2874294626690996701413020374704218142771453367500895941194052721099603737319629596698725770031529801 : Int) * 593832237549569108101674394940474473543644248120755020216538650898473276539264602478649913812290814621253449 := rfl
  have hBridge19 : (q11EdgeS002G009082F04LogP4 * (q11EdgeS002G009082F04LogY ^ 2)) = q11EdgeS002G009082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082F04LogY ^ 2) 4 q11EdgeS002G009082F04LogP4 q11EdgeS002G009082F04LogP5 q11EdgeS002G009082F04LogP4_exact hBridge19
theorem q11EdgeS002G009082F04LogP6_exact : (q11EdgeS002G009082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G009082F04LogP6 := by
  have hBridge1 : q11EdgeS002G009082F04LogP6 = N3.frac (223994595353969454886051593252818463633970975941518196212739891611362157980426683760575957393324614373011801286701776561) (2130082992001526813714528832736717463668447660477295839899324142364213025490352919213049086619665785863680784190935324189953130161) := rfl
  have hBridge2 : q11EdgeS002G009082F04LogP5 = N3.frac (2874294626690996701413020374704218142771453367500895941194052721099603737319629596698725770031529801) (593832237549569108101674394940474473543644248120755020216538650898473276539264602478649913812290814621253449) := rfl
  have hBridge3 : q11EdgeS002G009082F04LogY = N3.frac (-8827813069) (59891663667) := rfl
  have hInt4 : (59891663667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59891663667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3587011376801047886889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8827813069 : Int) * (-8827813069 : Int) * (3587011376801047886889 : Int) = (77930283581207198761 : Int) * 59891663667 * 59891663667 := rfl
  have hBridge8 : (q11EdgeS002G009082F04LogY * q11EdgeS002G009082F04LogY) = N3.frac (77930283581207198761) (3587011376801047886889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082F04LogY ^ 2) = (q11EdgeS002G009082F04LogY * q11EdgeS002G009082F04LogY) := pow_two q11EdgeS002G009082F04LogY
  have hBridge10 : (q11EdgeS002G009082F04LogY ^ 2) = N3.frac (77930283581207198761) (3587011376801047886889) := hBridge9.trans hBridge8
  have hInt11 : (593832237549569108101674394940474473543644248120755020216538650898473276539264602478649913812290814621253449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3587011376801047886889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2130082992001526813714528832736717463668447660477295839899324142364213025490352919213049086619665785863680784190935324189953130161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2874294626690996701413020374704218142771453367500895941194052721099603737319629596698725770031529801 : Int) * (77930283581207198761 : Int) * (2130082992001526813714528832736717463668447660477295839899324142364213025490352919213049086619665785863680784190935324189953130161 : Int) = (223994595353969454886051593252818463633970975941518196212739891611362157980426683760575957393324614373011801286701776561 : Int) * 593832237549569108101674394940474473543644248120755020216538650898473276539264602478649913812290814621253449 * 3587011376801047886889 := rfl
  have hBridge15 : (q11EdgeS002G009082F04LogP5 * (q11EdgeS002G009082F04LogY ^ 2)) = N3.frac (223994595353969454886051593252818463633970975941518196212739891611362157980426683760575957393324614373011801286701776561) (2130082992001526813714528832736717463668447660477295839899324142364213025490352919213049086619665785863680784190935324189953130161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2130082992001526813714528832736717463668447660477295839899324142364213025490352919213049086619665785863680784190935324189953130161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2130082992001526813714528832736717463668447660477295839899324142364213025490352919213049086619665785863680784190935324189953130161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (223994595353969454886051593252818463633970975941518196212739891611362157980426683760575957393324614373011801286701776561 : Int) * 2130082992001526813714528832736717463668447660477295839899324142364213025490352919213049086619665785863680784190935324189953130161 = (223994595353969454886051593252818463633970975941518196212739891611362157980426683760575957393324614373011801286701776561 : Int) * 2130082992001526813714528832736717463668447660477295839899324142364213025490352919213049086619665785863680784190935324189953130161 := rfl
  have hBridge19 : (q11EdgeS002G009082F04LogP5 * (q11EdgeS002G009082F04LogY ^ 2)) = q11EdgeS002G009082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082F04LogY ^ 2) 5 q11EdgeS002G009082F04LogP5 q11EdgeS002G009082F04LogP6 q11EdgeS002G009082F04LogP5_exact hBridge19
def q11EdgeS002G009082F04LogPositive : QI := ⟨((4246233908521 : Rat) / 1099511627776), ((4246233908593 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G009082F04LogPositive_exact : logPos q11EdgeS002G009082F04LogArgument q11EdgeS002G009082F04LogK = q11EdgeS002G009082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G009082F04LogArgument q11EdgeS002G009082F04LogK q11EdgeS002G009082F04LogDown q11EdgeS002G009082F04LogUp q11EdgeS002G009082F04LogY q11EdgeS002G009082F04LogH0 q11EdgeS002G009082F04LogP6 q11EdgeS002G009082F04LogPositive
    q11EdgeS002G009082F04LogDown_exact q11EdgeS002G009082F04LogUp_exact q11EdgeS002G009082F04LogY_exact q11EdgeS002G009082F04LogH0_exact q11EdgeS002G009082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082F04LogDown = N3.frac (25531925299) (34359738368) := rfl
  have hBridge5 : q11EdgeS002G009082F04LogUp = N3.frac (817021609569) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G009082F04LogY = N3.frac (-8827813069) (59891663667) := rfl
  have hBridge7 : q11EdgeS002G009082F04LogH0 = N3.frac (8529741331283524172515274673114255025528882047810046147607569195358893124065857907136360632655586476196556804) (8467607831725337282190542298225284159789001315795951214198791873922674498800624887195563585841924578858613995) := rfl
  have hBridge8 : q11EdgeS002G009082F04LogP6 = N3.frac (223994595353969454886051593252818463633970975941518196212739891611362157980426683760575957393324614373011801286701776561) (2130082992001526813714528832736717463668447660477295839899324142364213025490352919213049086619665785863680784190935324189953130161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt11 : (0 : Int) * 34359738368 < (25531925299 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25531925298 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G009082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (59891663667 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59891663666 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-8827813069 : Int) * 1 < (0 : Int) * 59891663667 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8827813068 rfl
  have hBridge16 : q11EdgeS002G009082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G009082F04LogY) = N3.frac (8827813069) (59891663667) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-8827813069) (59891663667))
  have hInt18 : (59891663667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8467607831725337282190542298225284159789001315795951214198791873922674498800624887195563585841924578858613995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (507139120321749032827091828333645929893585552491471564521134317790709489047284820633346509137757029904980728134319219665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-8827813069 : Int) * (8529741331283524172515274673114255025528882047810046147607569195358893124065857907136360632655586476196556804 : Int) * (507139120321749032827091828333645929893585552491471564521134317790709489047284820633346509137757029904980728134319219665 : Int) = (-75298961999494153234507752361442723444562793578617008211343202426111050866002818849315352758054094470427621567152071476 : Int) * 59891663667 * 8467607831725337282190542298225284159789001315795951214198791873922674498800624887195563585841924578858613995 := rfl
  have hBridge22 : (q11EdgeS002G009082F04LogY * q11EdgeS002G009082F04LogH0) = N3.frac (-75298961999494153234507752361442723444562793578617008211343202426111050866002818849315352758054094470427621567152071476) (507139120321749032827091828333645929893585552491471564521134317790709489047284820633346509137757029904980728134319219665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (507139120321749032827091828333645929893585552491471564521134317790709489047284820633346509137757029904980728134319219665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (507139120321749032827091828333645929893585552491471564521134317790709489047284820633346509137757029904980728134319219665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-75298961999494153234507752361442723444562793578617008211343202426111050866002818849315352758054094470427621567152071476 : Int) * (507139120321749032827091828333645929893585552491471564521134317790709489047284820633346509137757029904980728134319219665 : Int) = (-150597923998988306469015504722885446889125587157234016422686404852222101732005637698630705516108188940855243134304142952 : Int) * 1 * 507139120321749032827091828333645929893585552491471564521134317790709489047284820633346509137757029904980728134319219665 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G009082F04LogY * q11EdgeS002G009082F04LogH0)) = N3.frac (-150597923998988306469015504722885446889125587157234016422686404852222101732005637698630705516108188940855243134304142952) (507139120321749032827091828333645929893585552491471564521134317790709489047284820633346509137757029904980728134319219665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (59891663667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2130082992001526813714528832736717463668447660477295839899324142364213025490352919213049086619665785863680784190935324189953130161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (127574214139752495077472723801641581495635959281299211132908600675090672739808714790639558213386573194894812637414309146534282092096485560387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8827813069 : Int) * (223994595353969454886051593252818463633970975941518196212739891611362157980426683760575957393324614373011801286701776561 : Int) * (127574214139752495077472723801641581495635959281299211132908600675090672739808714790639558213386573194894812637414309146534282092096485560387 : Int) = (1977382416251138234869892160725503054352470213783218912228131519464426327111653325097942503643978204121458820289976959030713675709 : Int) * 59891663667 * 2130082992001526813714528832736717463668447660477295839899324142364213025490352919213049086619665785863680784190935324189953130161 := rfl
  have hBridge32 : ((-q11EdgeS002G009082F04LogY) * q11EdgeS002G009082F04LogP6) = N3.frac (1977382416251138234869892160725503054352470213783218912228131519464426327111653325097942503643978204121458820289976959030713675709) (127574214139752495077472723801641581495635959281299211132908600675090672739808714790639558213386573194894812637414309146534282092096485560387) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (59891663667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (59891663667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3587011376801047886889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-8827813069 : Int) * (-8827813069 : Int) * (3587011376801047886889 : Int) = (77930283581207198761 : Int) * 59891663667 * 59891663667 := rfl
  have hBridge37 : (q11EdgeS002G009082F04LogY * q11EdgeS002G009082F04LogY) = N3.frac (77930283581207198761) (3587011376801047886889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G009082F04LogY ^ 2) = (q11EdgeS002G009082F04LogY * q11EdgeS002G009082F04LogY) := pow_two q11EdgeS002G009082F04LogY
  have hBridge39 : (q11EdgeS002G009082F04LogY ^ 2) = N3.frac (77930283581207198761) (3587011376801047886889) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3587011376801047886889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3587011376801047886889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3587011376801047886889 - (77930283581207198761 : Int) * 1) * (3587011376801047886889 : Int) = (3509081093219840688128 : Int) * 1 * 3587011376801047886889 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G009082F04LogY ^ 2)) = N3.frac (3509081093219840688128) (3587011376801047886889) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (127574214139752495077472723801641581495635959281299211132908600675090672739808714790639558213386573194894812637414309146534282092096485560387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3587011376801047886889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (124802576795678359392893887185152919071307197900713619535045630106102816088132636761954301701387713341122842430415365581236358595174490701824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3509081093219840688128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1977382416251138234869892160725503054352470213783218912228131519464426327111653325097942503643978204121458820289976959030713675709 : Int) * 3587011376801047886889 * (124802576795678359392893887185152919071307197900713619535045630106102816088132636761954301701387713341122842430415365581236358595174490701824 : Int) = (1977382416251138234869892160725503054352470213783218912228131519464426327111653325097942503643978204121458820289976959030713675709 : Int) * 127574214139752495077472723801641581495635959281299211132908600675090672739808714790639558213386573194894812637414309146534282092096485560387 * (3509081093219840688128 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G009082F04LogY) * q11EdgeS002G009082F04LogP6) / ((1 : Rat) - (q11EdgeS002G009082F04LogY ^ 2))) = N3.frac (1977382416251138234869892160725503054352470213783218912228131519464426327111653325097942503643978204121458820289976959030713675709) (124802576795678359392893887185152919071307197900713619535045630106102816088132636761954301701387713341122842430415365581236358595174490701824) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (124802576795678359392893887185152919071307197900713619535045630106102816088132636761954301701387713341122842430415365581236358595174490701824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (62401288397839179696446943592576459535653598950356809767522815053051408044066318380977150850693856670561421215207682790618179297587245350912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1977382416251138234869892160725503054352470213783218912228131519464426327111653325097942503643978204121458820289976959030713675709 : Int) * (62401288397839179696446943592576459535653598950356809767522815053051408044066318380977150850693856670561421215207682790618179297587245350912 : Int) = (1977382416251138234869892160725503054352470213783218912228131519464426327111653325097942503643978204121458820289976959030713675709 : Int) * 1 * 124802576795678359392893887185152919071307197900713619535045630106102816088132636761954301701387713341122842430415365581236358595174490701824 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G009082F04LogY) * q11EdgeS002G009082F04LogP6) / ((1 : Rat) - (q11EdgeS002G009082F04LogY ^ 2)))) = N3.frac (1977382416251138234869892160725503054352470213783218912228131519464426327111653325097942503643978204121458820289976959030713675709) (62401288397839179696446943592576459535653598950356809767522815053051408044066318380977150850693856670561421215207682790618179297587245350912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS002G009082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS002G009082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G009082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G009082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((817021609569 : Int) * 34359738368 - (25531925299 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge71 : (q11EdgeS002G009082F04LogUp - q11EdgeS002G009082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (817021609568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (25531925299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 34359738368 * (817021609568 : Int) = (1 : Int) * 1099511627776 * (25531925299 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G009082F04LogUp - q11EdgeS002G009082F04LogDown) / q11EdgeS002G009082F04LogDown) = N3.frac (1) (817021609568) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (507139120321749032827091828333645929893585552491471564521134317790709489047284820633346509137757029904980728134319219665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (62401288397839179696446943592576459535653598950356809767522815053051408044066318380977150850693856670561421215207682790618179297587245350912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (24024496033168084183132073283141936921226635595887371760496283795424792096965532576676203077517134818166147167854957874387999029571089460101120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-150597923998988306469015504722885446889125587157234016422686404852222101732005637698630705516108188940855243134304142952 : Int) * 62401288397839179696446943592576459535653598950356809767522815053051408044066318380977150850693856670561421215207682790618179297587245350912 - (1977382416251138234869892160725503054352470213783218912228131519464426327111653325097942503643978204121458820289976959030713675709 : Int) * 507139120321749032827091828333645929893585552491471564521134317790709489047284820633346509137757029904980728134319219665) * (24024496033168084183132073283141936921226635595887371760496283795424792096965532576676203077517134818166147167854957874387999029571089460101120 : Int) = (-7134214425831905206371507613453102337337618259087942593589682069228507658090951092304408870275132415977247019386497128298487916634445742345021 : Int) * 507139120321749032827091828333645929893585552491471564521134317790709489047284820633346509137757029904980728134319219665 * 62401288397839179696446943592576459535653598950356809767522815053051408044066318380977150850693856670561421215207682790618179297587245350912 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G009082F04LogY * q11EdgeS002G009082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G009082F04LogY) * q11EdgeS002G009082F04LogP6) / ((1 : Rat) - (q11EdgeS002G009082F04LogY ^ 2))))) = N3.frac (-7134214425831905206371507613453102337337618259087942593589682069228507658090951092304408870275132415977247019386497128298487916634445742345021) (24024496033168084183132073283141936921226635595887371760496283795424792096965532576676203077517134818166147167854957874387999029571089460101120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G009082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (24024496033168084183132073283141936921226635595887371760496283795424792096965532576676203077517134818166147167854957874387999029571089460101120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2291154483143623750985343292535966579554236945713746238755825404684523782440713174502964313270295602623572079453941142500686552960499712000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7134214425831905206371507613453102337337618259087942593589682069228507658090951092304408870275132415977247019386497128298487916634445742345021 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 24024496033168084183132073283141936921226635595887371760496283795424792096965532576676203077517134818166147167854957874387999029571089460101120) * (2291154483143623750985343292535966579554236945713746238755825404684523782440713174502964313270295602623572079453941142500686552960499712000000000000000000000 : Int) = (8848271914744604309859356434372320476819316375892966685327004273331245373758639499869596784595652279600064965921353427898630365506678608625787599587846249299 : Int) * 24024496033168084183132073283141936921226635595887371760496283795424792096965532576676203077517134818166147167854957874387999029571089460101120 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G009082F04LogY * q11EdgeS002G009082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G009082F04LogY) * q11EdgeS002G009082F04LogP6) / ((1 : Rat) - (q11EdgeS002G009082F04LogY ^ 2))))) + ((q11EdgeS002G009082F04LogK : Rat) * L2.lo)) = N3.frac (8848271914744604309859356434372320476819316375892966685327004273331245373758639499869596784595652279600064965921353427898630365506678608625787599587846249299) (2291154483143623750985343292535966579554236945713746238755825404684523782440713174502964313270295602623572079453941142500686552960499712000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (507139120321749032827091828333645929893585552491471564521134317790709489047284820633346509137757029904980728134319219665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (62401288397839179696446943592576459535653598950356809767522815053051408044066318380977150850693856670561421215207682790618179297587245350912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (24024496033168084183132073283141936921226635595887371760496283795424792096965532576676203077517134818166147167854957874387999029571089460101120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-150597923998988306469015504722885446889125587157234016422686404852222101732005637698630705516108188940855243134304142952 : Int) * 62401288397839179696446943592576459535653598950356809767522815053051408044066318380977150850693856670561421215207682790618179297587245350912 + (1977382416251138234869892160725503054352470213783218912228131519464426327111653325097942503643978204121458820289976959030713675709 : Int) * 507139120321749032827091828333645929893585552491471564521134317790709489047284820633346509137757029904980728134319219665) * (24024496033168084183132073283141936921226635595887371760496283795424792096965532576676203077517134818166147167854957874387999029571089460101120 : Int) = (-7134214424309320745858131172603285373578980907236540528976603506812846388103342820428435809949716688171383802212973836675205658180796212049091 : Int) * 507139120321749032827091828333645929893585552491471564521134317790709489047284820633346509137757029904980728134319219665 * 62401288397839179696446943592576459535653598950356809767522815053051408044066318380977150850693856670561421215207682790618179297587245350912 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G009082F04LogY * q11EdgeS002G009082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G009082F04LogY) * q11EdgeS002G009082F04LogP6) / ((1 : Rat) - (q11EdgeS002G009082F04LogY ^ 2))))) = N3.frac (-7134214424309320745858131172603285373578980907236540528976603506812846388103342820428435809949716688171383802212973836675205658180796212049091) (24024496033168084183132073283141936921226635595887371760496283795424792096965532576676203077517134818166147167854957874387999029571089460101120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (24024496033168084183132073283141936921226635595887371760496283795424792096965532576676203077517134818166147167854957874387999029571089460101120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (817021609568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (24024496033168084183132073283141936921226635595887371760496283795424792096965532576676203077517134818166147167854957874387999029571089460101120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7134214424309320745858131172603285373578980907236540528976603506812846388103342820428435809949716688171383802212973836675205658180796212049091 : Int) * 817021609568 + (1 : Int) * 24024496033168084183132073283141936921226635595887371760496283795424792096965532576676203077517134818166147167854957874387999029571089460101120) * (24024496033168084183132073283141936921226635595887371760496283795424792096965532576676203077517134818166147167854957874387999029571089460101120 : Int) = (-7134214424279915775718025537840873510934975858724498336416862524017661339860928849349153870169781123110320975582788022774768888241043108525251 : Int) * 24024496033168084183132073283141936921226635595887371760496283795424792096965532576676203077517134818166147167854957874387999029571089460101120 * 817021609568 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G009082F04LogY * q11EdgeS002G009082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G009082F04LogY) * q11EdgeS002G009082F04LogP6) / ((1 : Rat) - (q11EdgeS002G009082F04LogY ^ 2))))) + ((q11EdgeS002G009082F04LogUp - q11EdgeS002G009082F04LogDown) / q11EdgeS002G009082F04LogDown)) = N3.frac (-7134214424279915775718025537840873510934975858724498336416862524017661339860928849349153870169781123110320975582788022774768888241043108525251) (24024496033168084183132073283141936921226635595887371760496283795424792096965532576676203077517134818166147167854957874387999029571089460101120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G009082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (24024496033168084183132073283141936921226635595887371760496283795424792096965532576676203077517134818166147167854957874387999029571089460101120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2291154483143623750985343292535966579554236945713746238755825404684523782440713174502964313270295602623572079453941142500686552960499712000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7134214424279915775718025537840873510934975858724498336416862524017661339860928849349153870169781123110320975582788022774768888241043108525251 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 24024496033168084183132073283141936921226635595887371760496283795424792096965532576676203077517134818166147167854957874387999029571089460101120) * (2291154483143623750985343292535966579554236945713746238755825404684523782440713174502964313270295602623572079453941142500686552960499712000000000000000000000 : Int) = (8848271914892613555807921827039255189372477504896710417655436295310212139047278563297312443993458875242820785458402903991227937013229624581340463107269403821 : Int) * 24024496033168084183132073283141936921226635595887371760496283795424792096965532576676203077517134818166147167854957874387999029571089460101120 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G009082F04LogY * q11EdgeS002G009082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G009082F04LogY) * q11EdgeS002G009082F04LogP6) / ((1 : Rat) - (q11EdgeS002G009082F04LogY ^ 2))))) + ((q11EdgeS002G009082F04LogUp - q11EdgeS002G009082F04LogDown) / q11EdgeS002G009082F04LogDown)) + ((q11EdgeS002G009082F04LogK : Rat) * L2.hi)) = N3.frac (8848271914892613555807921827039255189372477504896710417655436295310212139047278563297312443993458875242820785458402903991227937013229624581340463107269403821) (2291154483143623750985343292535966579554236945713746238755825404684523782440713174502964313270295602623572079453941142500686552960499712000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2291154483143623750985343292535966579554236945713746238755825404684523782440713174502964313270295602623572079453941142500686552960499712000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4246233908521 : Int) * 2291154483143623750985343292535966579554236945713746238755825404684523782440713174502964313270295602623572079453941142500686552960499712000000000000000000000 ≤ (8848271914744604309859356434372320476819316375892966685327004273331245373758639499869596784595652279600064965921353427898630365506678608625787599587846249299 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1143088900545004730540949236723991593786896304322287129113663269823059916371222925233315658222976129261218187642034595820684158363712120868536272759788929024 rfl
  have hInt115 : (8848271914744604309859356434372320476819316375892966685327004273331245373758639499869596784595652279600064965921353427898630365506678608625787599587846249299 : Int) * 1099511627776 < ((4246233908521 : Int)+1) * 2291154483143623750985343292535966579554236945713746238755825404684523782440713174502964313270295602623572079453941142500686552960499712000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1148065582598619020444394055811974985767340641391459109642162134861463866069490249269648655047319473362353891811906546680002394596787591131463727240211070975 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G009082F04LogY * q11EdgeS002G009082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G009082F04LogY) * q11EdgeS002G009082F04LogP6) / ((1 : Rat) - (q11EdgeS002G009082F04LogY ^ 2))))) + ((q11EdgeS002G009082F04LogK : Rat) * L2.lo))) = N3.frac (4246233908521) 1099511627776 := root129_rdn_cert (4246233908521 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2291154483143623750985343292535966579554236945713746238755825404684523782440713174502964313270295602623572079453941142500686552960499712000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4246233908593 : Int)-1) * 2291154483143623750985343292535966579554236945713746238755825404684523782440713174502964313270295602623572079453941142500686552960499712000000000000000000000 < (8848271914892613555807921827039255189372477504896710417655436295310212139047278563297312443993458875242820785458402903991227937013229624581340463107269403821 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1209007536153186473783575078315218330752269489038231309306816474338742472228342313290371315227468464665772745232165429544403099044709603127457093788784132095 rfl
  have hInt119 : (8848271914892613555807921827039255189372477504896710417655436295310212139047278563297312443993458875242820785458402903991227937013229624581340463107269403821 : Int) * 1099511627776 ≤ (4246233908593 : Int) * 2291154483143623750985343292535966579554236945713746238755825404684523782440713174502964313270295602623572079453941142500686552960499712000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1082146946990437277201768214220748248801967456675514929449008930345781310212370861212592998042827137957799334221775712956283453915790108872542906211215867904 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G009082F04LogY * q11EdgeS002G009082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G009082F04LogY) * q11EdgeS002G009082F04LogP6) / ((1 : Rat) - (q11EdgeS002G009082F04LogY ^ 2))))) + ((q11EdgeS002G009082F04LogUp - q11EdgeS002G009082F04LogDown) / q11EdgeS002G009082F04LogDown)) + ((q11EdgeS002G009082F04LogK : Rat) * L2.hi))) = N3.frac (4246233908593) 1099511627776 := root129_rup_cert (4246233908593 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G009082F04LogPositive.lo = N3.frac (4246233908521) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G009082F04LogPositive.hi = N3.frac (4246233908593) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4246233908521 : Int) * 1099511627776 = (4246233908521 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G009082F04LogY * q11EdgeS002G009082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G009082F04LogY) * q11EdgeS002G009082F04LogP6) / ((1 : Rat) - (q11EdgeS002G009082F04LogY ^ 2))))) + ((q11EdgeS002G009082F04LogK : Rat) * L2.lo))) = q11EdgeS002G009082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4246233908593 : Int) * 1099511627776 = (4246233908593 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G009082F04LogY * q11EdgeS002G009082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G009082F04LogY) * q11EdgeS002G009082F04LogP6) / ((1 : Rat) - (q11EdgeS002G009082F04LogY ^ 2))))) + ((q11EdgeS002G009082F04LogUp - q11EdgeS002G009082F04LogDown) / q11EdgeS002G009082F04LogDown)) + ((q11EdgeS002G009082F04LogK : Rat) * L2.hi))) = q11EdgeS002G009082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G009082F04LogValue : QI := ⟨((4246233908521 : Rat) / 1099511627776), ((4246233908593 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G009082F04LogValue_exact : logI q11EdgeS002G009082F04LogArgument = q11EdgeS002G009082F04LogValue := by
  refine q11LogI082_exact q11EdgeS002G009082F04LogArgument q11EdgeS002G009082F04LogK q11EdgeS002G009082F04LogPositive q11EdgeS002G009082F04LogValue q11EdgeS002G009082F04LogK_exact q11EdgeS002G009082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082F04LogArgument = N3.frac (4688241106138744697570149139460893904659321) (98581687391410157710469410639008025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98581687391410157710469410639008025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98581687391410157710469410639008024999999 rfl
  have hInt7 : (0 : Int) * 98581687391410157710469410639008025000000 < (4688241106138744697570149139460893904659321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4688241106138744697570149139460893904659320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G009082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G009082F04LogPositive.lo = N3.frac (4246233908521) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G009082F04LogPositive.hi = N3.frac (4246233908593) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G009082F04LogValue.lo = N3.frac (4246233908521) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G009082F04LogValue.hi = N3.frac (4246233908593) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4246233908521 : Int) * 1099511627776 = (4246233908521 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G009082F04LogPositive.lo = q11EdgeS002G009082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4246233908593 : Int) * 1099511627776 = (4246233908593 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G009082F04LogPositive.hi = q11EdgeS002G009082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G009082F04AtanMagnitude : Rat := ((2164675561075829119861 : Rat) / 49201843662500000000)
def q11EdgeS002G009082F04AtanReduced : Rat := ((49201843662500000000 : Rat) / 2164675561075829119861)
def q11EdgeS002G009082F04AtanRatio : Rat := ((49201843662500000000 : Rat) / 2164675561075829119861)
def q11EdgeS002G009082F04AtanDown : Rat := ((24991273605 : Rat) / 1099511627776)
def q11EdgeS002G009082F04AtanUp : Rat := ((12495636803 : Rat) / 549755813888)
def q11EdgeS002G009082F04AtanIndex : Nat := 0
theorem q11EdgeS002G009082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G009082F04AtanArgument = q11EdgeS002G009082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G009082F04AtanArgument = N3.frac (2164675561075829119861) (49201843662500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (49201843662500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49201843662499999999 rfl
  have hInt5 : (0 : Int) * 49201843662500000000 ≤ (2164675561075829119861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2164675561075829119861 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G009082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G009082F04AtanMagnitude = N3.frac (2164675561075829119861) (49201843662500000000) := rfl
  have hInt8 : (49201843662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (49201843662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2164675561075829119861 : Int) * 49201843662500000000 = (2164675561075829119861 : Int) * 49201843662500000000 := rfl
  have hBridge11 : q11EdgeS002G009082F04AtanArgument = q11EdgeS002G009082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G009082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G009082F04AtanMagnitude = q11EdgeS002G009082F04AtanReduced := by
  have hBridge1 : q11EdgeS002G009082F04AtanMagnitude = N3.frac (2164675561075829119861) (49201843662500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (49201843662500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49201843662499999999 rfl
  have hInt5 : (1 : Int) * 49201843662500000000 < (2164675561075829119861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2115473717413329119860 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G009082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (49201843662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2164675561075829119861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2164675561075829119861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 49201843662500000000 * (2164675561075829119861 : Int) = (49201843662500000000 : Int) * 1 * (2164675561075829119861 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G009082F04AtanMagnitude) = N3.frac (49201843662500000000) (2164675561075829119861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G009082F04AtanReduced = N3.frac (49201843662500000000) (2164675561075829119861) := rfl
  have hInt14 : (2164675561075829119861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2164675561075829119861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (49201843662500000000 : Int) * 2164675561075829119861 = (49201843662500000000 : Int) * 2164675561075829119861 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G009082F04AtanMagnitude) = q11EdgeS002G009082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G009082F04AtanIndex_exact : atIdx q11EdgeS002G009082F04AtanReduced = q11EdgeS002G009082F04AtanIndex := by
  have hBridge1 : q11EdgeS002G009082F04AtanReduced = N3.frac (49201843662500000000) (2164675561075829119861) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2164675561075829119861 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2164675561075829119860 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (49201843662500000000 : Int) * 8 < (1 : Int) * 2164675561075829119861 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1771060811775829119860 rfl
  have hBridge13 : q11EdgeS002G009082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G009082F04AtanIndex]
theorem q11EdgeS002G009082F04AtanRatio_exact : (q11EdgeS002G009082F04AtanReduced - (q11EdgeS002G009082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G009082F04AtanReduced * ((q11EdgeS002G009082F04AtanIndex : Rat) / 4)) = q11EdgeS002G009082F04AtanRatio := by
  have hBridge1 : q11EdgeS002G009082F04AtanReduced = N3.frac (49201843662500000000) (2164675561075829119861) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G009082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G009082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G009082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G009082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2164675561075829119861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2164675561075829119861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((49201843662500000000 : Int) * 1 - (0 : Int) * 2164675561075829119861) * (2164675561075829119861 : Int) = (49201843662500000000 : Int) * 2164675561075829119861 * 1 := rfl
  have hBridge16 : (q11EdgeS002G009082F04AtanReduced - ((q11EdgeS002G009082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (49201843662500000000) (2164675561075829119861) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2164675561075829119861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49201843662500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2164675561075829119861 * 1 := rfl
  have hBridge22 : (q11EdgeS002G009082F04AtanReduced * ((q11EdgeS002G009082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G009082F04AtanReduced * ((q11EdgeS002G009082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2164675561075829119861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2164675561075829119861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (49201843662500000000 : Int) * 1 * (2164675561075829119861 : Int) = (49201843662500000000 : Int) * 2164675561075829119861 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G009082F04AtanReduced - ((q11EdgeS002G009082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G009082F04AtanReduced * ((q11EdgeS002G009082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (49201843662500000000) (2164675561075829119861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G009082F04AtanRatio = N3.frac (49201843662500000000) (2164675561075829119861) := rfl
  have hInt35 : (2164675561075829119861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2164675561075829119861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (49201843662500000000 : Int) * 2164675561075829119861 = (49201843662500000000 : Int) * 2164675561075829119861 := rfl
  have hBridge38 : ((q11EdgeS002G009082F04AtanReduced - ((q11EdgeS002G009082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G009082F04AtanReduced * ((q11EdgeS002G009082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G009082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G009082F04AtanDown_exact : rdn q11EdgeS002G009082F04AtanRatio = q11EdgeS002G009082F04AtanDown := by
  have hBridge1 : q11EdgeS002G009082F04AtanRatio = N3.frac (49201843662500000000) (2164675561075829119861) := rfl
  have hInt2 : 0 < (2164675561075829119861 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (24991273605 : Int) * 2164675561075829119861 ≤ (49201843662500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2032710882927409431095 rfl
  have hInt4 : (49201843662500000000 : Int) * 1099511627776 < ((24991273605 : Int)+1) * 2164675561075829119861 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131964678148419688765 rfl
  have hBridge5 : (rdn q11EdgeS002G009082F04AtanRatio) = N3.frac (24991273605) 1099511627776 := root129_rdn_cert (24991273605 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G009082F04AtanDown = N3.frac (24991273605) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24991273605 : Int) * 1099511627776 = (24991273605 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G009082F04AtanRatio) = q11EdgeS002G009082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G009082F04AtanUp_exact : rup q11EdgeS002G009082F04AtanRatio = q11EdgeS002G009082F04AtanUp := by
  have hBridge1 : q11EdgeS002G009082F04AtanRatio = N3.frac (49201843662500000000) (2164675561075829119861) := rfl
  have hInt2 : 0 < (2164675561075829119861 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((24991273606 : Int)-1) * 2164675561075829119861 < (49201843662500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2032710882927409431094 rfl
  have hInt4 : (49201843662500000000 : Int) * 1099511627776 ≤ (24991273606 : Int) * 2164675561075829119861 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 131964678148419688766 rfl
  have hBridge5 : (rup q11EdgeS002G009082F04AtanRatio) = N3.frac (24991273606) 1099511627776 := root129_rup_cert (24991273606 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G009082F04AtanUp = N3.frac (12495636803) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24991273606 : Int) * 549755813888 = (12495636803 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G009082F04AtanRatio) = q11EdgeS002G009082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G009082F04AtanH0 : Rat := ((198799010347073341624726327206187695288516549351039801094052045398900989990233084732035398965956892244800114605224609660977 : Rat) / (77 * 2 ^ 400))
def q11EdgeS002G009082F04AtanH1 : Rat := ((164420038472575574062053412648264089580231761443902156647731098092082972040458715884529910581722997 : Rat) / (231 * 2 ^ 320))
def q11EdgeS002G009082F04AtanH2 : Rat := ((135997040100059497875042685585398881049788277555743158942763342863485703877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G009082F04AtanH3 : Rat := ((16070060858272991456868488797959999495512387845911 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G009082F04AtanH4 : Rat := ((13292562941953321194503711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G009082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G009082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G009082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G009082F04AtanP1 : Rat := ((624563756399969696025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G009082F04AtanP2 : Rat := ((390079885808440687431080297538330900800625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G009082F04AtanP3 : Rat := ((243629758776590945597446234899188726118674523326590410380015625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G009082F04AtanP4 : Rat := ((152162317312326126418449840873073474726443923335158148551372084328062354266000390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G009082F04AtanP5 : Rat := ((95035068483110546414708536082542193444831707575408716158822516812877446847941593279235225730812509765625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G009082F04AtanP6 : Rat := ((59355459361539892884887480036936705132289815492557006685509997605203635042612806588452802850794002211030767694724375244140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G009082F04AtanH6_exact : hsum (-q11EdgeS002G009082F04AtanDown ^ 2) 6 0 = q11EdgeS002G009082F04AtanH6 := by
  have hBridge1 : q11EdgeS002G009082F04AtanDown = N3.frac (24991273605) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24991273605 : Int) * (24991273605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (624563756399969696025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G009082F04AtanDown * q11EdgeS002G009082F04AtanDown) = N3.frac (624563756399969696025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F04AtanDown ^ 2) = (q11EdgeS002G009082F04AtanDown * q11EdgeS002G009082F04AtanDown) := pow_two q11EdgeS002G009082F04AtanDown
  have hBridge8 : (q11EdgeS002G009082F04AtanDown ^ 2) = N3.frac (624563756399969696025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082F04AtanDown ^ 2)) = N3.frac (-624563756399969696025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (624563756399969696025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G009082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G009082F04AtanH5_exact : hsum (-q11EdgeS002G009082F04AtanDown ^ 2) 5 1 = q11EdgeS002G009082F04AtanH5 := by
  have hBridge1 : q11EdgeS002G009082F04AtanDown = N3.frac (24991273605) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24991273605 : Int) * (24991273605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (624563756399969696025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G009082F04AtanDown * q11EdgeS002G009082F04AtanDown) = N3.frac (624563756399969696025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F04AtanDown ^ 2) = (q11EdgeS002G009082F04AtanDown * q11EdgeS002G009082F04AtanDown) := pow_two q11EdgeS002G009082F04AtanDown
  have hBridge8 : (q11EdgeS002G009082F04AtanDown ^ 2) = N3.frac (624563756399969696025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082F04AtanDown ^ 2)) = N3.frac (-624563756399969696025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (624563756399969696025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-624563756399969696025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G009082F04AtanDown ^ 2)) * q11EdgeS002G009082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G009082F04AtanDown ^ 2)) * q11EdgeS002G009082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G009082F04AtanDown ^ 2)) * q11EdgeS002G009082F04AtanH6)) = q11EdgeS002G009082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082F04AtanDown ^ 2) 5 0 q11EdgeS002G009082F04AtanH6 q11EdgeS002G009082F04AtanH5 q11EdgeS002G009082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5784a750cb306de4 : q11EdgeS002G009082F04AtanH4 = N3.frac (13292562941953321194503711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G009082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082F04AtanH4_exact : hsum (-q11EdgeS002G009082F04AtanDown ^ 2) 4 2 = q11EdgeS002G009082F04AtanH4 := by
  have hBridge1 : q11EdgeS002G009082F04AtanDown = N3.frac (24991273605) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24991273605 : Int) * (24991273605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (624563756399969696025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G009082F04AtanDown * q11EdgeS002G009082F04AtanDown) = N3.frac (624563756399969696025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F04AtanDown ^ 2) = (q11EdgeS002G009082F04AtanDown * q11EdgeS002G009082F04AtanDown) := pow_two q11EdgeS002G009082F04AtanDown
  have hBridge8 : (q11EdgeS002G009082F04AtanDown ^ 2) = N3.frac (624563756399969696025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082F04AtanDown ^ 2)) = N3.frac (-624563756399969696025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (624563756399969696025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082F04AtanH4 = N3.frac (13292562941953321194503711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5784a750cb306de4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-624563756399969696025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-624563756399969696025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G009082F04AtanDown ^ 2)) * q11EdgeS002G009082F04AtanH5) = N3.frac (-624563756399969696025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-624563756399969696025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13292562941953321194503711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G009082F04AtanDown ^ 2)) * q11EdgeS002G009082F04AtanH5)) = N3.frac (13292562941953321194503711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13292562941953321194503711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13292562941953321194503711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G009082F04AtanDown ^ 2)) * q11EdgeS002G009082F04AtanH5)) = q11EdgeS002G009082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082F04AtanDown ^ 2) 4 1 q11EdgeS002G009082F04AtanH5 q11EdgeS002G009082F04AtanH4 q11EdgeS002G009082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e522dbd73a30d7cd : q11EdgeS002G009082F04AtanH3 = N3.frac (16070060858272991456868488797959999495512387845911) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G009082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082F04AtanH3_exact : hsum (-q11EdgeS002G009082F04AtanDown ^ 2) 3 3 = q11EdgeS002G009082F04AtanH3 := by
  have hBridge1 : q11EdgeS002G009082F04AtanDown = N3.frac (24991273605) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24991273605 : Int) * (24991273605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (624563756399969696025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G009082F04AtanDown * q11EdgeS002G009082F04AtanDown) = N3.frac (624563756399969696025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F04AtanDown ^ 2) = (q11EdgeS002G009082F04AtanDown * q11EdgeS002G009082F04AtanDown) := pow_two q11EdgeS002G009082F04AtanDown
  have hBridge8 : (q11EdgeS002G009082F04AtanDown ^ 2) = N3.frac (624563756399969696025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082F04AtanDown ^ 2)) = N3.frac (-624563756399969696025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (624563756399969696025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082F04AtanH3 = N3.frac (16070060858272991456868488797959999495512387845911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e522dbd73a30d7cd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082F04AtanH4 = N3.frac (13292562941953321194503711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5784a750cb306de4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-624563756399969696025 : Int) * (13292562941953321194503711 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-922450338134377624577765988444817243267160975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G009082F04AtanDown ^ 2)) * q11EdgeS002G009082F04AtanH4) = N3.frac (-922450338134377624577765988444817243267160975) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-922450338134377624577765988444817243267160975 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16070060858272991456868488797959999495512387845911 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G009082F04AtanDown ^ 2)) * q11EdgeS002G009082F04AtanH4)) = N3.frac (16070060858272991456868488797959999495512387845911) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16070060858272991456868488797959999495512387845911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16070060858272991456868488797959999495512387845911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G009082F04AtanDown ^ 2)) * q11EdgeS002G009082F04AtanH4)) = q11EdgeS002G009082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082F04AtanDown ^ 2) 3 2 q11EdgeS002G009082F04AtanH4 q11EdgeS002G009082F04AtanH3 q11EdgeS002G009082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3fdf31ecd39ae517 : q11EdgeS002G009082F04AtanH2 = N3.frac (135997040100059497875042685585398881049788277555743158942763342863485703877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G009082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082F04AtanH2_exact : hsum (-q11EdgeS002G009082F04AtanDown ^ 2) 2 4 = q11EdgeS002G009082F04AtanH2 := by
  have hBridge1 : q11EdgeS002G009082F04AtanDown = N3.frac (24991273605) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24991273605 : Int) * (24991273605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (624563756399969696025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G009082F04AtanDown * q11EdgeS002G009082F04AtanDown) = N3.frac (624563756399969696025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F04AtanDown ^ 2) = (q11EdgeS002G009082F04AtanDown * q11EdgeS002G009082F04AtanDown) := pow_two q11EdgeS002G009082F04AtanDown
  have hBridge8 : (q11EdgeS002G009082F04AtanDown ^ 2) = N3.frac (624563756399969696025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082F04AtanDown ^ 2)) = N3.frac (-624563756399969696025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (624563756399969696025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082F04AtanH2 = N3.frac (135997040100059497875042685585398881049788277555743158942763342863485703877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3fdf31ecd39ae517
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082F04AtanH3 = N3.frac (16070060858272991456868488797959999495512387845911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e522dbd73a30d7cd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-624563756399969696025 : Int) * (16070060858272991456868488797959999495512387845911 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-10036777575219100574244394361168933785596500735900166520066927209203775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G009082F04AtanDown ^ 2)) * q11EdgeS002G009082F04AtanH3) = N3.frac (-10036777575219100574244394361168933785596500735900166520066927209203775) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-10036777575219100574244394361168933785596500735900166520066927209203775 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135997040100059497875042685585398881049788277555743158942763342863485703877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G009082F04AtanDown ^ 2)) * q11EdgeS002G009082F04AtanH3)) = N3.frac (135997040100059497875042685585398881049788277555743158942763342863485703877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135997040100059497875042685585398881049788277555743158942763342863485703877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135997040100059497875042685585398881049788277555743158942763342863485703877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G009082F04AtanDown ^ 2)) * q11EdgeS002G009082F04AtanH3)) = q11EdgeS002G009082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082F04AtanDown ^ 2) 2 3 q11EdgeS002G009082F04AtanH3 q11EdgeS002G009082F04AtanH2 q11EdgeS002G009082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1aa29d586b205b5a : q11EdgeS002G009082F04AtanH1 = N3.frac (164420038472575574062053412648264089580231761443902156647731098092082972040458715884529910581722997) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G009082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082F04AtanH1_exact : hsum (-q11EdgeS002G009082F04AtanDown ^ 2) 1 5 = q11EdgeS002G009082F04AtanH1 := by
  have hBridge1 : q11EdgeS002G009082F04AtanDown = N3.frac (24991273605) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24991273605 : Int) * (24991273605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (624563756399969696025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G009082F04AtanDown * q11EdgeS002G009082F04AtanDown) = N3.frac (624563756399969696025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F04AtanDown ^ 2) = (q11EdgeS002G009082F04AtanDown * q11EdgeS002G009082F04AtanDown) := pow_two q11EdgeS002G009082F04AtanDown
  have hBridge8 : (q11EdgeS002G009082F04AtanDown ^ 2) = N3.frac (624563756399969696025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082F04AtanDown ^ 2)) = N3.frac (-624563756399969696025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (624563756399969696025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082F04AtanH1 = N3.frac (164420038472575574062053412648264089580231761443902156647731098092082972040458715884529910581722997) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1aa29d586b205b5a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082F04AtanH2 = N3.frac (135997040100059497875042685585398881049788277555743158942763342863485703877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3fdf31ecd39ae517
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-624563756399969696025 : Int) * (135997040100059497875042685585398881049788277555743158942763342863485703877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-16987764444834094121086242263807748058828925853368879397035236742648948216868822412723370797785 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G009082F04AtanDown ^ 2)) * q11EdgeS002G009082F04AtanH2) = N3.frac (-16987764444834094121086242263807748058828925853368879397035236742648948216868822412723370797785) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-16987764444834094121086242263807748058828925853368879397035236742648948216868822412723370797785 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (164420038472575574062053412648264089580231761443902156647731098092082972040458715884529910581722997 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G009082F04AtanDown ^ 2)) * q11EdgeS002G009082F04AtanH2)) = N3.frac (164420038472575574062053412648264089580231761443902156647731098092082972040458715884529910581722997) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (164420038472575574062053412648264089580231761443902156647731098092082972040458715884529910581722997 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (164420038472575574062053412648264089580231761443902156647731098092082972040458715884529910581722997 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G009082F04AtanDown ^ 2)) * q11EdgeS002G009082F04AtanH2)) = q11EdgeS002G009082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082F04AtanDown ^ 2) 1 4 q11EdgeS002G009082F04AtanH2 q11EdgeS002G009082F04AtanH1 q11EdgeS002G009082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_30e762f893088615 : q11EdgeS002G009082F04AtanH0 = N3.frac (198799010347073341624726327206187695288516549351039801094052045398900989990233084732035398965956892244800114605224609660977) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G009082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082F04AtanH0_exact : hsum (-q11EdgeS002G009082F04AtanDown ^ 2) 0 6 = q11EdgeS002G009082F04AtanH0 := by
  have hBridge1 : q11EdgeS002G009082F04AtanDown = N3.frac (24991273605) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24991273605 : Int) * (24991273605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (624563756399969696025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G009082F04AtanDown * q11EdgeS002G009082F04AtanDown) = N3.frac (624563756399969696025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F04AtanDown ^ 2) = (q11EdgeS002G009082F04AtanDown * q11EdgeS002G009082F04AtanDown) := pow_two q11EdgeS002G009082F04AtanDown
  have hBridge8 : (q11EdgeS002G009082F04AtanDown ^ 2) = N3.frac (624563756399969696025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082F04AtanDown ^ 2)) = N3.frac (-624563756399969696025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (624563756399969696025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082F04AtanH0 = N3.frac (198799010347073341624726327206187695288516549351039801094052045398900989990233084732035398965956892244800114605224609660977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_30e762f893088615
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082F04AtanH1 = N3.frac (164420038472575574062053412648264089580231761443902156647731098092082972040458715884529910581722997) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1aa29d586b205b5a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-624563756399969696025 : Int) * (164420038472575574062053412648264089580231761443902156647731098092082972040458715884529910581722997 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-34230265618619778779449038044219034870796696810409393908725054728876905063687254447293236613720775764429636676947328975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G009082F04AtanDown ^ 2)) * q11EdgeS002G009082F04AtanH1) = N3.frac (-34230265618619778779449038044219034870796696810409393908725054728876905063687254447293236613720775764429636676947328975) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-34230265618619778779449038044219034870796696810409393908725054728876905063687254447293236613720775764429636676947328975 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198799010347073341624726327206187695288516549351039801094052045398900989990233084732035398965956892244800114605224609660977 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G009082F04AtanDown ^ 2)) * q11EdgeS002G009082F04AtanH1)) = N3.frac (198799010347073341624726327206187695288516549351039801094052045398900989990233084732035398965956892244800114605224609660977) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198799010347073341624726327206187695288516549351039801094052045398900989990233084732035398965956892244800114605224609660977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198799010347073341624726327206187695288516549351039801094052045398900989990233084732035398965956892244800114605224609660977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G009082F04AtanDown ^ 2)) * q11EdgeS002G009082F04AtanH1)) = q11EdgeS002G009082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082F04AtanDown ^ 2) 0 5 q11EdgeS002G009082F04AtanH1 q11EdgeS002G009082F04AtanH0 q11EdgeS002G009082F04AtanH1_exact hBridge33
theorem q11EdgeS002G009082F04AtanP0_exact : (q11EdgeS002G009082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G009082F04AtanP0 := by
  have hBridge1 : q11EdgeS002G009082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G009082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f92c9ab84767b0c5 : q11EdgeS002G009082F04AtanP1 = N3.frac (624563756399969696025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G009082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082F04AtanP1_exact : (q11EdgeS002G009082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G009082F04AtanP1 := by
  have hBridge1 : q11EdgeS002G009082F04AtanP1 = N3.frac (624563756399969696025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f92c9ab84767b0c5
  have hBridge2 : q11EdgeS002G009082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G009082F04AtanDown = N3.frac (24991273605) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24991273605 : Int) * (24991273605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (624563756399969696025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G009082F04AtanDown * q11EdgeS002G009082F04AtanDown) = N3.frac (624563756399969696025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082F04AtanDown ^ 2) = (q11EdgeS002G009082F04AtanDown * q11EdgeS002G009082F04AtanDown) := pow_two q11EdgeS002G009082F04AtanDown
  have hBridge10 : (q11EdgeS002G009082F04AtanDown ^ 2) = N3.frac (624563756399969696025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (624563756399969696025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (624563756399969696025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082F04AtanP0 * (q11EdgeS002G009082F04AtanDown ^ 2)) = N3.frac (624563756399969696025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (624563756399969696025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (624563756399969696025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082F04AtanP0 * (q11EdgeS002G009082F04AtanDown ^ 2)) = q11EdgeS002G009082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082F04AtanDown ^ 2) 0 q11EdgeS002G009082F04AtanP0 q11EdgeS002G009082F04AtanP1 q11EdgeS002G009082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e2c7e2b15432e4c5 : q11EdgeS002G009082F04AtanP2 = N3.frac (390079885808440687431080297538330900800625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G009082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082F04AtanP2_exact : (q11EdgeS002G009082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G009082F04AtanP2 := by
  have hBridge1 : q11EdgeS002G009082F04AtanP2 = N3.frac (390079885808440687431080297538330900800625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e2c7e2b15432e4c5
  have hBridge2 : q11EdgeS002G009082F04AtanP1 = N3.frac (624563756399969696025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f92c9ab84767b0c5
  have hBridge3 : q11EdgeS002G009082F04AtanDown = N3.frac (24991273605) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24991273605 : Int) * (24991273605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (624563756399969696025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G009082F04AtanDown * q11EdgeS002G009082F04AtanDown) = N3.frac (624563756399969696025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082F04AtanDown ^ 2) = (q11EdgeS002G009082F04AtanDown * q11EdgeS002G009082F04AtanDown) := pow_two q11EdgeS002G009082F04AtanDown
  have hBridge10 : (q11EdgeS002G009082F04AtanDown ^ 2) = N3.frac (624563756399969696025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (624563756399969696025 : Int) * (624563756399969696025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (390079885808440687431080297538330900800625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082F04AtanP1 * (q11EdgeS002G009082F04AtanDown ^ 2)) = N3.frac (390079885808440687431080297538330900800625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (390079885808440687431080297538330900800625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (390079885808440687431080297538330900800625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082F04AtanP1 * (q11EdgeS002G009082F04AtanDown ^ 2)) = q11EdgeS002G009082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082F04AtanDown ^ 2) 1 q11EdgeS002G009082F04AtanP1 q11EdgeS002G009082F04AtanP2 q11EdgeS002G009082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_eb8fab8d5bf5a56d : q11EdgeS002G009082F04AtanP3 = N3.frac (243629758776590945597446234899188726118674523326590410380015625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G009082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082F04AtanP3_exact : (q11EdgeS002G009082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G009082F04AtanP3 := by
  have hBridge1 : q11EdgeS002G009082F04AtanP3 = N3.frac (243629758776590945597446234899188726118674523326590410380015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_eb8fab8d5bf5a56d
  have hBridge2 : q11EdgeS002G009082F04AtanP2 = N3.frac (390079885808440687431080297538330900800625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e2c7e2b15432e4c5
  have hBridge3 : q11EdgeS002G009082F04AtanDown = N3.frac (24991273605) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24991273605 : Int) * (24991273605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (624563756399969696025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G009082F04AtanDown * q11EdgeS002G009082F04AtanDown) = N3.frac (624563756399969696025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082F04AtanDown ^ 2) = (q11EdgeS002G009082F04AtanDown * q11EdgeS002G009082F04AtanDown) := pow_two q11EdgeS002G009082F04AtanDown
  have hBridge10 : (q11EdgeS002G009082F04AtanDown ^ 2) = N3.frac (624563756399969696025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (390079885808440687431080297538330900800625 : Int) * (624563756399969696025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (243629758776590945597446234899188726118674523326590410380015625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082F04AtanP2 * (q11EdgeS002G009082F04AtanDown ^ 2)) = N3.frac (243629758776590945597446234899188726118674523326590410380015625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (243629758776590945597446234899188726118674523326590410380015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (243629758776590945597446234899188726118674523326590410380015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082F04AtanP2 * (q11EdgeS002G009082F04AtanDown ^ 2)) = q11EdgeS002G009082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082F04AtanDown ^ 2) 2 q11EdgeS002G009082F04AtanP2 q11EdgeS002G009082F04AtanP3 q11EdgeS002G009082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0de5307917118f1b : q11EdgeS002G009082F04AtanP4 = N3.frac (152162317312326126418449840873073474726443923335158148551372084328062354266000390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G009082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082F04AtanP4_exact : (q11EdgeS002G009082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G009082F04AtanP4 := by
  have hBridge1 : q11EdgeS002G009082F04AtanP4 = N3.frac (152162317312326126418449840873073474726443923335158148551372084328062354266000390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0de5307917118f1b
  have hBridge2 : q11EdgeS002G009082F04AtanP3 = N3.frac (243629758776590945597446234899188726118674523326590410380015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_eb8fab8d5bf5a56d
  have hBridge3 : q11EdgeS002G009082F04AtanDown = N3.frac (24991273605) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24991273605 : Int) * (24991273605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (624563756399969696025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G009082F04AtanDown * q11EdgeS002G009082F04AtanDown) = N3.frac (624563756399969696025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082F04AtanDown ^ 2) = (q11EdgeS002G009082F04AtanDown * q11EdgeS002G009082F04AtanDown) := pow_two q11EdgeS002G009082F04AtanDown
  have hBridge10 : (q11EdgeS002G009082F04AtanDown ^ 2) = N3.frac (624563756399969696025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (243629758776590945597446234899188726118674523326590410380015625 : Int) * (624563756399969696025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (152162317312326126418449840873073474726443923335158148551372084328062354266000390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082F04AtanP3 * (q11EdgeS002G009082F04AtanDown ^ 2)) = N3.frac (152162317312326126418449840873073474726443923335158148551372084328062354266000390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (152162317312326126418449840873073474726443923335158148551372084328062354266000390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (152162317312326126418449840873073474726443923335158148551372084328062354266000390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082F04AtanP3 * (q11EdgeS002G009082F04AtanDown ^ 2)) = q11EdgeS002G009082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082F04AtanDown ^ 2) 3 q11EdgeS002G009082F04AtanP3 q11EdgeS002G009082F04AtanP4 q11EdgeS002G009082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2700814f77c5fb08 : q11EdgeS002G009082F04AtanP5 = N3.frac (95035068483110546414708536082542193444831707575408716158822516812877446847941593279235225730812509765625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G009082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082F04AtanP5_exact : (q11EdgeS002G009082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G009082F04AtanP5 := by
  have hBridge1 : q11EdgeS002G009082F04AtanP5 = N3.frac (95035068483110546414708536082542193444831707575408716158822516812877446847941593279235225730812509765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2700814f77c5fb08
  have hBridge2 : q11EdgeS002G009082F04AtanP4 = N3.frac (152162317312326126418449840873073474726443923335158148551372084328062354266000390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0de5307917118f1b
  have hBridge3 : q11EdgeS002G009082F04AtanDown = N3.frac (24991273605) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24991273605 : Int) * (24991273605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (624563756399969696025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G009082F04AtanDown * q11EdgeS002G009082F04AtanDown) = N3.frac (624563756399969696025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082F04AtanDown ^ 2) = (q11EdgeS002G009082F04AtanDown * q11EdgeS002G009082F04AtanDown) := pow_two q11EdgeS002G009082F04AtanDown
  have hBridge10 : (q11EdgeS002G009082F04AtanDown ^ 2) = N3.frac (624563756399969696025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (152162317312326126418449840873073474726443923335158148551372084328062354266000390625 : Int) * (624563756399969696025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (95035068483110546414708536082542193444831707575408716158822516812877446847941593279235225730812509765625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082F04AtanP4 * (q11EdgeS002G009082F04AtanDown ^ 2)) = N3.frac (95035068483110546414708536082542193444831707575408716158822516812877446847941593279235225730812509765625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (95035068483110546414708536082542193444831707575408716158822516812877446847941593279235225730812509765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (95035068483110546414708536082542193444831707575408716158822516812877446847941593279235225730812509765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082F04AtanP4 * (q11EdgeS002G009082F04AtanDown ^ 2)) = q11EdgeS002G009082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082F04AtanDown ^ 2) 4 q11EdgeS002G009082F04AtanP4 q11EdgeS002G009082F04AtanP5 q11EdgeS002G009082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e3ac9e9afe1b1c6f : q11EdgeS002G009082F04AtanP6 = N3.frac (59355459361539892884887480036936705132289815492557006685509997605203635042612806588452802850794002211030767694724375244140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G009082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082F04AtanP6_exact : (q11EdgeS002G009082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G009082F04AtanP6 := by
  have hBridge1 : q11EdgeS002G009082F04AtanP6 = N3.frac (59355459361539892884887480036936705132289815492557006685509997605203635042612806588452802850794002211030767694724375244140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e3ac9e9afe1b1c6f
  have hBridge2 : q11EdgeS002G009082F04AtanP5 = N3.frac (95035068483110546414708536082542193444831707575408716158822516812877446847941593279235225730812509765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2700814f77c5fb08
  have hBridge3 : q11EdgeS002G009082F04AtanDown = N3.frac (24991273605) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24991273605 : Int) * (24991273605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (624563756399969696025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G009082F04AtanDown * q11EdgeS002G009082F04AtanDown) = N3.frac (624563756399969696025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082F04AtanDown ^ 2) = (q11EdgeS002G009082F04AtanDown * q11EdgeS002G009082F04AtanDown) := pow_two q11EdgeS002G009082F04AtanDown
  have hBridge10 : (q11EdgeS002G009082F04AtanDown ^ 2) = N3.frac (624563756399969696025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (95035068483110546414708536082542193444831707575408716158822516812877446847941593279235225730812509765625 : Int) * (624563756399969696025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (59355459361539892884887480036936705132289815492557006685509997605203635042612806588452802850794002211030767694724375244140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082F04AtanP5 * (q11EdgeS002G009082F04AtanDown ^ 2)) = N3.frac (59355459361539892884887480036936705132289815492557006685509997605203635042612806588452802850794002211030767694724375244140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (59355459361539892884887480036936705132289815492557006685509997605203635042612806588452802850794002211030767694724375244140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (59355459361539892884887480036936705132289815492557006685509997605203635042612806588452802850794002211030767694724375244140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082F04AtanP5 * (q11EdgeS002G009082F04AtanDown ^ 2)) = q11EdgeS002G009082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082F04AtanDown ^ 2) 5 q11EdgeS002G009082F04AtanP5 q11EdgeS002G009082F04AtanP6 q11EdgeS002G009082F04AtanP5_exact hBridge19
def q11EdgeS002G009082F04AtanSeries : QI := ⟨((78081044211719493563340246256164473142943262566068604809942972104621851187281248378444274080366984371406082416058584396829953297816139620382918584459566439855 : Rat) / (1001 * 2 ^ 520)), ((78081044214844363862434993232605076089856348868742228899170960651497804143117404248026498443631348163036099356159261957597803436472419048463393241051651187281 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS002G009082F04AtanShifted : QI := ⟨((78081044211719493563340246256164473142943262566068604809942972104621851187281248378444274080366984371406082416058584396829953297816139620382918584459566439855 : Rat) / (1001 * 2 ^ 520)), ((78081044214844363862434993232605076089856348868742228899170960651497804143117404248026498443631348163036099356159261957597803436472419048463393241051651187281 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS002G009082F04AtanPositive : QI := ⟨((507250788652534366002874969532984949958989532733326886332140390990391330431246214993150548875999790037766163982705182552657877484761940764438077613438833307211861995973687423 : Rat) / (95462799072265625 * 2 ^ 520)), ((507250788652832376859148039212332699073851525860422567581324498807610547230299960327412828975841575283858647735991159685893669087651331736129053988213897360610658697957951361 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS002G009082F04AtanValue : QI := ⟨((1702121854961 : Rat) / 1099511627776), ((1702121854963 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_947d9e3be06d6e4d : q11EdgeS002G009082F04AtanSeries.lo = N3.frac (78081044211719493563340246256164473142943262566068604809942972104621851187281248378444274080366984371406082416058584396829953297816139620382918584459566439855) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G009082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f958d8a5e8f57506 : q11EdgeS002G009082F04AtanSeries.hi = N3.frac (78081044214844363862434993232605076089856348868742228899170960651497804143117404248026498443631348163036099356159261957597803436472419048463393241051651187281) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G009082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082F04AtanSeries_exact : atser q11EdgeS002G009082F04AtanRatio = q11EdgeS002G009082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G009082F04AtanRatio q11EdgeS002G009082F04AtanDown q11EdgeS002G009082F04AtanUp q11EdgeS002G009082F04AtanH0 q11EdgeS002G009082F04AtanP6 q11EdgeS002G009082F04AtanSeries
    q11EdgeS002G009082F04AtanDown_exact q11EdgeS002G009082F04AtanUp_exact q11EdgeS002G009082F04AtanH0_exact q11EdgeS002G009082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082F04AtanDown = N3.frac (24991273605) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G009082F04AtanUp = N3.frac (12495636803) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G009082F04AtanH0 = N3.frac (198799010347073341624726327206187695288516549351039801094052045398900989990233084732035398965956892244800114605224609660977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_30e762f893088615
  have hBridge7 : q11EdgeS002G009082F04AtanP6 = N3.frac (59355459361539892884887480036936705132289815492557006685509997605203635042612806588452802850794002211030767694724375244140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e3ac9e9afe1b1c6f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (24991273605 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24991273605 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G009082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (24991273605 : Int) * (198799010347073341624726327206187695288516549351039801094052045398900989990233084732035398965956892244800114605224609660977 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (4968240459986935891545170876456591941939686499402320860386233004673816007151281298261444764103562774725302302634524782516802498612085 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G009082F04AtanDown * q11EdgeS002G009082F04AtanH0) = N3.frac (4968240459986935891545170876456591941939686499402320860386233004673816007151281298261444764103562774725302302634524782516802498612085) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (24991273605 : Int) * (59355459361539892884887480036936705132289815492557006685509997605203635042612806588452802850794002211030767694724375244140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1483368524854702077208615783242060704028262499129459995137394539114538815090502483528970629673316900748844864532051976789007032470703125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G009082F04AtanDown * q11EdgeS002G009082F04AtanP6) = N3.frac (1483368524854702077208615783242060704028262499129459995137394539114538815090502483528970629673316900748844864532051976789007032470703125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1483368524854702077208615783242060704028262499129459995137394539114538815090502483528970629673316900748844864532051976789007032470703125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1483368524854702077208615783242060704028262499129459995137394539114538815090502483528970629673316900748844864532051976789007032470703125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G009082F04AtanDown * q11EdgeS002G009082F04AtanP6) / (13 : Rat)) = N3.frac (1483368524854702077208615783242060704028262499129459995137394539114538815090502483528970629673316900748844864532051976789007032470703125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((4968240459986935891545170876456591941939686499402320860386233004673816007151281298261444764103562774725302302634524782516802498612085 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1483368524854702077208615783242060704028262499129459995137394539114538815090502483528970629673316900748844864532051976789007032470703125 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (78081044211719493563340246256164473142943262566068604809942972104621851187281248378444274080366984371406082416058584396829953297816139620382918584459566439855 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G009082F04AtanDown * q11EdgeS002G009082F04AtanH0) - ((q11EdgeS002G009082F04AtanDown * q11EdgeS002G009082F04AtanP6) / (13 : Rat))) = N3.frac (78081044211719493563340246256164473142943262566068604809942972104621851187281248378444274080366984371406082416058584396829953297816139620382918584459566439855) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((4968240459986935891545170876456591941939686499402320860386233004673816007151281298261444764103562774725302302634524782516802498612085 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1483368524854702077208615783242060704028262499129459995137394539114538815090502483528970629673316900748844864532051976789007032470703125 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (78081044211719493563568685008992097262833389396687882158363324529487788026532407137467913057890921753869543893028275199545275406954075624808425667460054721105 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G009082F04AtanDown * q11EdgeS002G009082F04AtanH0) + ((q11EdgeS002G009082F04AtanDown * q11EdgeS002G009082F04AtanP6) / (13 : Rat))) = N3.frac (78081044211719493563568685008992097262833389396687882158363324529487788026532407137467913057890921753869543893028275199545275406954075624808425667460054721105) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((12495636803 : Int) * 1099511627776 - (24991273605 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G009082F04AtanUp - q11EdgeS002G009082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((78081044211719493563568685008992097262833389396687882158363324529487788026532407137467913057890921753869543893028275199545275406954075624808425667460054721105 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (78081044214844363862434993232605076089856348868742228899170960651497804143117404248026498443631348163036099356159261957597803436472419048463393241051651187281 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G009082F04AtanDown * q11EdgeS002G009082F04AtanH0) + ((q11EdgeS002G009082F04AtanDown * q11EdgeS002G009082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G009082F04AtanUp - q11EdgeS002G009082F04AtanDown)) = N3.frac (78081044214844363862434993232605076089856348868742228899170960651497804143117404248026498443631348163036099356159261957597803436472419048463393241051651187281) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G009082F04AtanSeries.lo = N3.frac (78081044211719493563340246256164473142943262566068604809942972104621851187281248378444274080366984371406082416058584396829953297816139620382918584459566439855) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_947d9e3be06d6e4d
  have hBridge52 : q11EdgeS002G009082F04AtanSeries.hi = N3.frac (78081044214844363862434993232605076089856348868742228899170960651497804143117404248026498443631348163036099356159261957597803436472419048463393241051651187281) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f958d8a5e8f57506
  have hInt53 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (78081044211719493563340246256164473142943262566068604809942972104621851187281248378444274080366984371406082416058584396829953297816139620382918584459566439855 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (78081044211719493563340246256164473142943262566068604809942972104621851187281248378444274080366984371406082416058584396829953297816139620382918584459566439855 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G009082F04AtanDown * q11EdgeS002G009082F04AtanH0) - ((q11EdgeS002G009082F04AtanDown * q11EdgeS002G009082F04AtanP6) / (13 : Rat))) = q11EdgeS002G009082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (78081044214844363862434993232605076089856348868742228899170960651497804143117404248026498443631348163036099356159261957597803436472419048463393241051651187281 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (78081044214844363862434993232605076089856348868742228899170960651497804143117404248026498443631348163036099356159261957597803436472419048463393241051651187281 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G009082F04AtanDown * q11EdgeS002G009082F04AtanH0) + ((q11EdgeS002G009082F04AtanDown * q11EdgeS002G009082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G009082F04AtanUp - q11EdgeS002G009082F04AtanDown)) = q11EdgeS002G009082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2abf6fed18a2913a : q11EdgeS002G009082F04AtanShifted.lo = N3.frac (78081044211719493563340246256164473142943262566068604809942972104621851187281248378444274080366984371406082416058584396829953297816139620382918584459566439855) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G009082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cbd819f1c1c166d7 : q11EdgeS002G009082F04AtanShifted.hi = N3.frac (78081044214844363862434993232605076089856348868742228899170960651497804143117404248026498443631348163036099356159261957597803436472419048463393241051651187281) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G009082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082F04AtanShifted_exact : atanS q11EdgeS002G009082F04AtanReduced = q11EdgeS002G009082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G009082F04AtanReduced q11EdgeS002G009082F04AtanRatio q11EdgeS002G009082F04AtanIndex q11EdgeS002G009082F04AtanSeries q11EdgeS002G009082F04AtanShifted
    q11EdgeS002G009082F04AtanIndex_exact q11EdgeS002G009082F04AtanRatio_exact q11EdgeS002G009082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082F04AtanSeries.lo = N3.frac (78081044211719493563340246256164473142943262566068604809942972104621851187281248378444274080366984371406082416058584396829953297816139620382918584459566439855) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_947d9e3be06d6e4d
  have hBridge5 : q11EdgeS002G009082F04AtanSeries.hi = N3.frac (78081044214844363862434993232605076089856348868742228899170960651497804143117404248026498443631348163036099356159261957597803436472419048463393241051651187281) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f958d8a5e8f57506
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (78081044211719493563340246256164473142943262566068604809942972104621851187281248378444274080366984371406082416058584396829953297816139620382918584459566439855 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (78081044211719493563340246256164473142943262566068604809942972104621851187281248378444274080366984371406082416058584396829953297816139620382918584459566439855 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G009082F04AtanSeries.lo) = N3.frac (78081044211719493563340246256164473142943262566068604809942972104621851187281248378444274080366984371406082416058584396829953297816139620382918584459566439855) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (78081044214844363862434993232605076089856348868742228899170960651497804143117404248026498443631348163036099356159261957597803436472419048463393241051651187281 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (78081044214844363862434993232605076089856348868742228899170960651497804143117404248026498443631348163036099356159261957597803436472419048463393241051651187281 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G009082F04AtanSeries.hi) = N3.frac (78081044214844363862434993232605076089856348868742228899170960651497804143117404248026498443631348163036099356159261957597803436472419048463393241051651187281) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G009082F04AtanShifted.lo = N3.frac (78081044211719493563340246256164473142943262566068604809942972104621851187281248378444274080366984371406082416058584396829953297816139620382918584459566439855) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2abf6fed18a2913a
  have hBridge17 : q11EdgeS002G009082F04AtanShifted.hi = N3.frac (78081044214844363862434993232605076089856348868742228899170960651497804143117404248026498443631348163036099356159261957597803436472419048463393241051651187281) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cbd819f1c1c166d7
  have hInt18 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (78081044211719493563340246256164473142943262566068604809942972104621851187281248378444274080366984371406082416058584396829953297816139620382918584459566439855 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (78081044211719493563340246256164473142943262566068604809942972104621851187281248378444274080366984371406082416058584396829953297816139620382918584459566439855 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G009082F04AtanSeries.lo) = q11EdgeS002G009082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (78081044214844363862434993232605076089856348868742228899170960651497804143117404248026498443631348163036099356159261957597803436472419048463393241051651187281 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (78081044214844363862434993232605076089856348868742228899170960651497804143117404248026498443631348163036099356159261957597803436472419048463393241051651187281 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G009082F04AtanSeries.hi) = q11EdgeS002G009082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G009082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_364e05d3139d9369 : q11EdgeS002G009082F04AtanPositive.lo = N3.frac (507250788652534366002874969532984949958989532733326886332140390990391330431246214993150548875999790037766163982705182552657877484761940764438077613438833307211861995973687423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G009082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b6573e8f38afcd01 : q11EdgeS002G009082F04AtanPositive.hi = N3.frac (507250788652832376859148039212332699073851525860422567581324498807610547230299960327412828975841575283858647735991159685893669087651331736129053988213897360610658697957951361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G009082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082F04AtanPositive_exact : atanP q11EdgeS002G009082F04AtanMagnitude = q11EdgeS002G009082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G009082F04AtanMagnitude q11EdgeS002G009082F04AtanReduced q11EdgeS002G009082F04AtanShifted q11EdgeS002G009082F04AtanPositive
    q11EdgeS002G009082F04AtanReduced_exact q11EdgeS002G009082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082F04AtanMagnitude = N3.frac (2164675561075829119861) (49201843662500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (49201843662500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49201843662499999999 rfl
  have hInt7 : (1 : Int) * 49201843662500000000 < (2164675561075829119861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2115473717413329119860 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G009082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G009082F04AtanShifted.lo = N3.frac (78081044211719493563340246256164473142943262566068604809942972104621851187281248378444274080366984371406082416058584396829953297816139620382918584459566439855) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2abf6fed18a2913a
  have hBridge24 : q11EdgeS002G009082F04AtanShifted.hi = N3.frac (78081044214844363862434993232605076089856348868742228899170960651497804143117404248026498443631348163036099356159261957597803436472419048463393241051651187281) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cbd819f1c1c166d7
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (78081044214844363862434993232605076089856348868742228899170960651497804143117404248026498443631348163036099356159261957597803436472419048463393241051651187281 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (507250788652534366002874969532984949958989532733326886332140390990391330431246214993150548875999790037766163982705182552657877484761940764438077613438833307211861995973687423 : Int) * 100000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G009082F04AtanShifted.hi) = N3.frac (507250788652534366002874969532984949958989532733326886332140390990391330431246214993150548875999790037766163982705182552657877484761940764438077613438833307211861995973687423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (78081044211719493563340246256164473142943262566068604809942972104621851187281248378444274080366984371406082416058584396829953297816139620382918584459566439855 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (507250788652832376859148039212332699073851525860422567581324498807610547230299960327412828975841575283858647735991159685893669087651331736129053988213897360610658697957951361 : Int) * 200000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G009082F04AtanShifted.lo) = N3.frac (507250788652832376859148039212332699073851525860422567581324498807610547230299960327412828975841575283858647735991159685893669087651331736129053988213897360610658697957951361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G009082F04AtanPositive.lo = N3.frac (507250788652534366002874969532984949958989532733326886332140390990391330431246214993150548875999790037766163982705182552657877484761940764438077613438833307211861995973687423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_364e05d3139d9369
  have hBridge46 : q11EdgeS002G009082F04AtanPositive.hi = N3.frac (507250788652832376859148039212332699073851525860422567581324498807610547230299960327412828975841575283858647735991159685893669087651331736129053988213897360610658697957951361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b6573e8f38afcd01
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (507250788652534366002874969532984949958989532733326886332140390990391330431246214993150548875999790037766163982705182552657877484761940764438077613438833307211861995973687423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (507250788652534366002874969532984949958989532733326886332140390990391330431246214993150548875999790037766163982705182552657877484761940764438077613438833307211861995973687423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G009082F04AtanShifted.hi) = q11EdgeS002G009082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (507250788652832376859148039212332699073851525860422567581324498807610547230299960327412828975841575283858647735991159685893669087651331736129053988213897360610658697957951361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (507250788652832376859148039212332699073851525860422567581324498807610547230299960327412828975841575283858647735991159685893669087651331736129053988213897360610658697957951361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G009082F04AtanShifted.lo) = q11EdgeS002G009082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G009082F04AtanValue_exact : atanI q11EdgeS002G009082F04AtanArgument = q11EdgeS002G009082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G009082F04AtanArgument q11EdgeS002G009082F04AtanMagnitude q11EdgeS002G009082F04AtanPositive q11EdgeS002G009082F04AtanValue
    q11EdgeS002G009082F04AtanMagnitude_exact q11EdgeS002G009082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082F04AtanArgument = N3.frac (2164675561075829119861) (49201843662500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (49201843662500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49201843662499999999 rfl
  have hInt7 : (0 : Int) * 49201843662500000000 ≤ (2164675561075829119861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2164675561075829119861 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G009082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G009082F04AtanPositive.lo = N3.frac (507250788652534366002874969532984949958989532733326886332140390990391330431246214993150548875999790037766163982705182552657877484761940764438077613438833307211861995973687423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_364e05d3139d9369
  have hBridge10 : q11EdgeS002G009082F04AtanPositive.hi = N3.frac (507250788652832376859148039212332699073851525860422567581324498807610547230299960327412828975841575283858647735991159685893669087651331736129053988213897360610658697957951361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b6573e8f38afcd01
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1702121854961 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (507250788652534366002874969532984949958989532733326886332140390990391330431246214993150548875999790037766163982705182552657877484761940764438077613438833307211861995973687423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 245759448052026638132003625805195969794561577520440179241242175570156525818004778706670660249537070612504277066605528842342255671982179434025864689756829688901416527748661248 rfl
  have hInt13 : (507250788652534366002874969532984949958989532733326886332140390990391330431246214993150548875999790037766163982705182552657877484761940764438077613438833307211861995973687423 : Int) * 1099511627776 < ((1702121854961 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 81906951798377163056316662847246705342324291288470606186035290376266467202103144237144675992285935518299480014563234265680391708260948410612320921939707911098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS002G009082F04AtanPositive.lo) = N3.frac (1702121854961) 1099511627776 := root129_rdn_cert (1702121854961 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1702121854963 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (507250788652832376859148039212332699073851525860422567581324498807610547230299960327412828975841575283858647735991159685893669087651331736129053988213897360610658697957951361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 245759449877345260835597336396326551426372650301588851834952054179161361781981672457148420000681619495999226584236021051146060456962820669077782285235839167319828135344603135 rfl
  have hInt17 : (507250788652832376859148039212332699073851525860422567581324498807610547230299960327412828975841575283858647735991159685893669087651331736129053988213897360610658697957951361 : Int) * 1099511627776 ≤ (1702121854963 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 81906949973058540352722952256116123710513218507321933592325411767261631238126250486666916241141386634804530496932742056876586923280307175560403326460698432680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS002G009082F04AtanPositive.hi) = N3.frac (1702121854963) 1099511627776 := root129_rup_cert (1702121854963 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G009082F04AtanValue.lo = N3.frac (1702121854961) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G009082F04AtanValue.hi = N3.frac (1702121854963) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1702121854961 : Int) * 1099511627776 = (1702121854961 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G009082F04AtanPositive.lo) = q11EdgeS002G009082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1702121854963 : Int) * 1099511627776 = (1702121854963 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G009082F04AtanPositive.hi) = q11EdgeS002G009082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G009082F04 : EV := ⟨⟨((7323846783613 : Rat) / 1099511627776), ((3661923391931 : Rat) / 549755813888)⟩, ⟨((4246233908521 : Rat) / 2199023255552), ((4246233908593 : Rat) / 2199023255552)⟩, ⟨((1702121854961 : Rat) / 1099511627776), ((1702121854963 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G009082F04AtU_exact : edge q11EdgeS002G009082F04U q11EdgeS002G009082Y = q11EdgeS002G009082F04 := by
  refine q11Edge082_exact q11EdgeS002G009082F04U q11EdgeS002G009082Y q11EdgeS002G009082F04LogArgument q11EdgeS002G009082F04AtanArgument q11EdgeS002G009082F04LogValue q11EdgeS002G009082F04AtanValue q11EdgeS002G009082F04
    q11EdgeS002G009082F04LogArgument_exact q11EdgeS002G009082F04AtanArgument_exact q11EdgeS002G009082F04LogValue_exact q11EdgeS002G009082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082F04U = N3.frac (2164675561075829119861) (313977208394829445000) := rfl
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
  have hInt18 : (0 : Int) * 313977208394829445000 ≤ (2164675561075829119861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2164675561075829119861 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G009082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62795441678965889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62795441678965888 rfl
  have hInt22 : (0 : Int) * 62795441678965889 ≤ (9840368732500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9840368732500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G009082F04LogValue.lo = N3.frac (4246233908521) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G009082F04LogValue.hi = N3.frac (4246233908593) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4246233908521 : Int) * (2199023255552 : Int) = (4246233908521 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082F04LogValue.lo) = N3.frac (4246233908521) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4246233908593 : Int) * (2199023255552 : Int) = (4246233908593 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082F04LogValue.hi) = N3.frac (4246233908593) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G009082F04AtanValue.lo = N3.frac (1702121854961) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G009082F04AtanValue.hi = N3.frac (1702121854963) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4246233908521 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2047210652969 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082F04LogValue.lo) - (1 : Rat)) = N3.frac (2047210652969) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (690443182973526590347689328640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2164675561075829119861 : Int) * (2047210652969 : Int) * (690443182973526590347689328640000 : Int) = (4431546868856084572593702376517309 : Int) * 313977208394829445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G009082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082F04LogValue.lo) - (1 : Rat))) = N3.frac (4431546868856084572593702376517309) (690443182973526590347689328640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62795441678965889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2157634946792270594836529152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9840368732500000 : Int) * (1702121854961 : Int) * (2157634946792270594836529152 : Int) = (523422083764472637716640625 : Int) * 62795441678965889 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G009082Y * q11EdgeS002G009082F04AtanValue.lo) = N3.frac (523422083764472637716640625) (2157634946792270594836529152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (690443182973526590347689328640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2157634946792270594836529152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (690443182973526590347689328640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((4431546868856084572593702376517309 : Int) * 2157634946792270594836529152 + (523422083764472637716640625 : Int) * 690443182973526590347689328640000) * (690443182973526590347689328640000 : Int) = (4599041935660715816663027376517309 : Int) * 690443182973526590347689328640000 * 2157634946792270594836529152 := rfl
  have hBridge57 : ((q11EdgeS002G009082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082F04AtanValue.lo)) = N3.frac (4599041935660715816663027376517309) (690443182973526590347689328640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4246233908593 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2047210653041 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082F04LogValue.hi) - (1 : Rat)) = N3.frac (2047210653041) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (690443182973526590347689328640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2164675561075829119861 : Int) * (2047210653041 : Int) * (690443182973526590347689328640000 : Int) = (4431546869011941212991162073147301 : Int) * 313977208394829445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G009082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082F04LogValue.hi) - (1 : Rat))) = N3.frac (4431546869011941212991162073147301) (690443182973526590347689328640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62795441678965889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2157634946792270594836529152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (9840368732500000 : Int) * (1702121854963 : Int) * (2157634946792270594836529152 : Int) = (523422083765087660762421875 : Int) * 62795441678965889 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G009082Y * q11EdgeS002G009082F04AtanValue.hi) = N3.frac (523422083765087660762421875) (2157634946792270594836529152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (690443182973526590347689328640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2157634946792270594836529152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (690443182973526590347689328640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((4431546869011941212991162073147301 : Int) * 2157634946792270594836529152 + (523422083765087660762421875 : Int) * 690443182973526590347689328640000) * (690443182973526590347689328640000 : Int) = (4599041935816769264435137073147301 : Int) * 690443182973526590347689328640000 * 2157634946792270594836529152 := rfl
  have hBridge77 : ((q11EdgeS002G009082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082F04AtanValue.hi)) = N3.frac (4599041935816769264435137073147301) (690443182973526590347689328640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (690443182973526590347689328640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7323846783613 : Int) * 690443182973526590347689328640000 ≤ (4599041935660715816663027376517309 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 214745590859274303969932852854784 rfl
  have hInt80 : (4599041935660715816663027376517309 : Int) * 1099511627776 < ((7323846783613 : Int)+1) * 690443182973526590347689328640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 475697592114252286377756475785215 rfl
  have hBridge81 : (rdn ((q11EdgeS002G009082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082F04AtanValue.lo))) = N3.frac (7323846783613) 1099511627776 := root129_rdn_cert (7323846783613 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (690443182973526590347689328640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7323846783862 : Int)-1) * 690443182973526590347689328640000 < (4599041935816769264435137073147301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 567416593394013133019024851992575 rfl
  have hInt84 : (4599041935816769264435137073147301 : Int) * 1099511627776 ≤ (7323846783862 : Int) * 690443182973526590347689328640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123026589579513457328664476647424 rfl
  have hBridge85 : (rup ((q11EdgeS002G009082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082F04AtanValue.hi))) = N3.frac (7323846783862) 1099511627776 := root129_rup_cert (7323846783862 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G009082F04.g.lo = N3.frac (7323846783613) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7323846783613 : Int) * 1099511627776 = (7323846783613 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G009082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082F04AtanValue.lo))) = q11EdgeS002G009082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G009082F04.g.hi = N3.frac (3661923391931) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7323846783862 : Int) * 549755813888 = (3661923391931 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G009082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082F04AtanValue.hi))) = q11EdgeS002G009082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G009082F04.l.lo = N3.frac (4246233908521) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4246233908521 : Int) * 2199023255552 = (4246233908521 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082F04LogValue.lo) = q11EdgeS002G009082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G009082F04.l.hi = N3.frac (4246233908593) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4246233908593 : Int) * 2199023255552 = (4246233908593 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082F04LogValue.hi) = q11EdgeS002G009082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G009082F04.a.lo = N3.frac (1702121854961) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1702121854961 : Int) * 1099511627776 = (1702121854961 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G009082F04AtanValue.lo = q11EdgeS002G009082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G009082F04.a.hi = N3.frac (1702121854963) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1702121854963 : Int) * 1099511627776 = (1702121854963 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G009082F04AtanValue.hi = q11EdgeS002G009082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G009082F04_exact : edge (q11EdgeS002G009082X + frequencyEdge 4) q11EdgeS002G009082Y = q11EdgeS002G009082F04 := by
  rw [q11EdgeS002G009082F04U_exact]
  exact q11EdgeS002G009082F04AtU_exact

end Li2Lean.P0.Q11Data
end
