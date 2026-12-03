/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G013.Coordinates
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
def q11EdgeS000G013082P08U : Rat := ((14453123370740215831 : Rat) / 12501340258005845000)
def q11EdgeS000G013082P08LogArgument : Rat := ((208980630757442665408538060416463020561 : Rat) / 156283508246437647231616054164025000000)
def q11EdgeS000G013082P08AtanArgument : Rat := ((14453123370740215831 : Rat) / 296404432500000000)
theorem q11EdgeS000G013082P08U_exact : q11EdgeS000G013082X - pinnedEdge 8 = q11EdgeS000G013082P08U := by
  have hBridge1 : q11EdgeS000G013082X = N3.frac (30079798693247522081) (12501340258005845000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((30079798693247522081 : Int) * 32 - (40 : Int) * 12501340258005845000) * (12501340258005845000 : Int) = (14453123370740215831 : Int) * 12501340258005845000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G013082X - pinnedEdge 8) = N3.frac (14453123370740215831) (12501340258005845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G013082P08U = N3.frac (14453123370740215831) (12501340258005845000) := rfl
  have hInt9 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14453123370740215831 : Int) * 12501340258005845000 = (14453123370740215831 : Int) * 12501340258005845000 := rfl
  have hBridge12 : (q11EdgeS000G013082X - pinnedEdge 8) = q11EdgeS000G013082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G013082P08LogArgument_exact : q11EdgeS000G013082P08U ^ 2 + q11EdgeS000G013082Y ^ 2 = q11EdgeS000G013082P08LogArgument := by
  have hBridge1 : q11EdgeS000G013082P08U = N3.frac (14453123370740215831) (12501340258005845000) := rfl
  have hInt2 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14453123370740215831 : Int) * (14453123370740215831 : Int) * (156283508246437647231616054164025000000 : Int) = (208892775169837018352288060416463020561 : Int) * 12501340258005845000 * 12501340258005845000 := rfl
  have hBridge6 : (q11EdgeS000G013082P08U * q11EdgeS000G013082P08U) = N3.frac (208892775169837018352288060416463020561) (156283508246437647231616054164025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P08U ^ 2) = (q11EdgeS000G013082P08U * q11EdgeS000G013082P08U) := pow_two q11EdgeS000G013082P08U
  have hBridge8 : (q11EdgeS000G013082P08U ^ 2) = N3.frac (208892775169837018352288060416463020561) (156283508246437647231616054164025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082Y = N3.frac (59280886500000) (2500268051601169) := rfl
  have hInt10 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6251340329857505889264642166561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (59280886500000 : Int) * (59280886500000 : Int) * (6251340329857505889264642166561 : Int) = (3514223504225882250000000000 : Int) * 2500268051601169 * 2500268051601169 := rfl
  have hBridge14 : (q11EdgeS000G013082Y * q11EdgeS000G013082Y) = N3.frac (3514223504225882250000000000) (6251340329857505889264642166561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G013082Y ^ 2) = (q11EdgeS000G013082Y * q11EdgeS000G013082Y) := pow_two q11EdgeS000G013082Y
  have hBridge16 : (q11EdgeS000G013082Y ^ 2) = N3.frac (3514223504225882250000000000) (6251340329857505889264642166561) := hBridge15.trans hBridge14
  have hInt17 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6251340329857505889264642166561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((208892775169837018352288060416463020561 : Int) * 6251340329857505889264642166561 + (3514223504225882250000000000 : Int) * 156283508246437647231616054164025000000) * (156283508246437647231616054164025000000 : Int) = (208980630757442665408538060416463020561 : Int) * 156283508246437647231616054164025000000 * 6251340329857505889264642166561 := rfl
  have hBridge21 : ((q11EdgeS000G013082P08U ^ 2) + (q11EdgeS000G013082Y ^ 2)) = N3.frac (208980630757442665408538060416463020561) (156283508246437647231616054164025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G013082P08LogArgument = N3.frac (208980630757442665408538060416463020561) (156283508246437647231616054164025000000) := rfl
  have hInt23 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (208980630757442665408538060416463020561 : Int) * 156283508246437647231616054164025000000 = (208980630757442665408538060416463020561 : Int) * 156283508246437647231616054164025000000 := rfl
  have hBridge26 : ((q11EdgeS000G013082P08U ^ 2) + (q11EdgeS000G013082Y ^ 2)) = q11EdgeS000G013082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G013082P08AtanArgument_exact : q11EdgeS000G013082P08U / q11EdgeS000G013082Y = q11EdgeS000G013082P08AtanArgument := by
  have hBridge1 : q11EdgeS000G013082P08U = N3.frac (14453123370740215831) (12501340258005845000) := rfl
  have hBridge2 : q11EdgeS000G013082Y = N3.frac (59280886500000) (2500268051601169) := rfl
  have hInt3 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (296404432500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (59280886500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14453123370740215831 : Int) * 2500268051601169 * (296404432500000000 : Int) = (14453123370740215831 : Int) * 12501340258005845000 * (59280886500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G013082P08U / q11EdgeS000G013082Y) = N3.frac (14453123370740215831) (296404432500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G013082P08AtanArgument = N3.frac (14453123370740215831) (296404432500000000) := rfl
  have hInt10 : (296404432500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (296404432500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14453123370740215831 : Int) * 296404432500000000 = (14453123370740215831 : Int) * 296404432500000000 := rfl
  have hBridge13 : (q11EdgeS000G013082P08U / q11EdgeS000G013082Y) = q11EdgeS000G013082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G013082P08LogK : Int := 1
def q11EdgeS000G013082P08LogDown : Rat := ((367563788521 : Rat) / 549755813888)
def q11EdgeS000G013082P08LogUp : Rat := ((735127577043 : Rat) / 1099511627776)
def q11EdgeS000G013082P08LogY : Rat := ((-182192025367 : Rat) / 917319602409)
theorem q11EdgeS000G013082P08LogK_exact : logRed q11EdgeS000G013082P08LogArgument = q11EdgeS000G013082P08LogK := by
  have hBridge1 : q11EdgeS000G013082P08LogArgument = N3.frac (208980630757442665408538060416463020561) (156283508246437647231616054164025000000) := rfl
  have hInt2 : (156283508246437647231616054164025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-51119064286363573160952621959553562959 : Int) * 208980630757442665408538060416463020561 + (68355864404125493754878744845867121713 : Int) * 156283508246437647231616054164025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G013082P08LogArgument.num = (208980630757442665408538060416463020561 : Int) ∧ q11EdgeS000G013082P08LogArgument.den = (156283508246437647231616054164025000000 : Nat) := N3.canonical hInt2 (-51119064286363573160952621959553562959) (68355864404125493754878744845867121713) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 127 ≤ 208980630757442665408538060416463020561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (208980630757442665408538060416463020561 : Nat) < 2 ^ (127 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 208980630757442665408538060416463020561 = 127 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 126 ≤ 156283508246437647231616054164025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (156283508246437647231616054164025000000 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 156283508246437647231616054164025000000 = 126 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (312567016492875294463232108328050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (208980630757442665408538060416463020561 : Int) * 1 * (312567016492875294463232108328050000000 : Int) = (208980630757442665408538060416463020561 : Int) * 156283508246437647231616054164025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G013082P08LogArgument / pow2z (1 : Int)) = N3.frac (208980630757442665408538060416463020561) (312567016492875294463232108328050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (312567016492875294463232108328050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312567016492875294463232108328049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (208980630757442665408538060416463020561 : Int) * 3 ≤ (4 : Int) * 312567016492875294463232108328050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 623326173699173181627314252062810938317 rfl
  have hBridge42 : (q11EdgeS000G013082P08LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (312567016492875294463232108328050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312567016492875294463232108328049999999 rfl
  have hInt45 : (2 : Int) * 312567016492875294463232108328050000000 ≤ (208980630757442665408538060416463020561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1807859286577407299149964593289061683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G013082P08LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (127 : Int) - 126 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G013082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G013082P08LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 208980630757442665408538060416463020561 : Int) - (Nat.log2 156283508246437647231616054164025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G013082P08LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G013082P08LogDown_exact : rdn (q11EdgeS000G013082P08LogArgument / pow2z q11EdgeS000G013082P08LogK) = q11EdgeS000G013082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G013082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G013082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G013082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P08LogArgument = N3.frac (208980630757442665408538060416463020561) (156283508246437647231616054164025000000) := rfl
  have hInt10 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (312567016492875294463232108328050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (208980630757442665408538060416463020561 : Int) * 1 * (312567016492875294463232108328050000000 : Int) = (208980630757442665408538060416463020561 : Int) * 156283508246437647231616054164025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082P08LogArgument / pow2z q11EdgeS000G013082P08LogK) = N3.frac (208980630757442665408538060416463020561) (312567016492875294463232108328050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (312567016492875294463232108328050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (735127577042 : Int) * 312567016492875294463232108328050000000 ≤ (208980630757442665408538060416463020561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 116729195715713105698422020906766702336 rfl
  have hInt18 : (208980630757442665408538060416463020561 : Int) * 1099511627776 < ((735127577042 : Int)+1) * 312567016492875294463232108328050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195837820777162188764810087421283297663 rfl
  have hBridge19 : (rdn (q11EdgeS000G013082P08LogArgument / pow2z q11EdgeS000G013082P08LogK)) = N3.frac (735127577042) 1099511627776 := root129_rdn_cert (735127577042 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G013082P08LogDown = N3.frac (367563788521) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (735127577042 : Int) * 549755813888 = (367563788521 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G013082P08LogArgument / pow2z q11EdgeS000G013082P08LogK)) = q11EdgeS000G013082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G013082P08LogUp_exact : rup (q11EdgeS000G013082P08LogArgument / pow2z q11EdgeS000G013082P08LogK) = q11EdgeS000G013082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G013082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G013082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G013082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P08LogArgument = N3.frac (208980630757442665408538060416463020561) (156283508246437647231616054164025000000) := rfl
  have hInt10 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (312567016492875294463232108328050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (208980630757442665408538060416463020561 : Int) * 1 * (312567016492875294463232108328050000000 : Int) = (208980630757442665408538060416463020561 : Int) * 156283508246437647231616054164025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082P08LogArgument / pow2z q11EdgeS000G013082P08LogK) = N3.frac (208980630757442665408538060416463020561) (312567016492875294463232108328050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (312567016492875294463232108328050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((735127577043 : Int)-1) * 312567016492875294463232108328050000000 < (208980630757442665408538060416463020561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116729195715713105698422020906766702335 rfl
  have hInt18 : (208980630757442665408538060416463020561 : Int) * 1099511627776 ≤ (735127577043 : Int) * 312567016492875294463232108328050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 195837820777162188764810087421283297664 rfl
  have hBridge19 : (rup (q11EdgeS000G013082P08LogArgument / pow2z q11EdgeS000G013082P08LogK)) = N3.frac (735127577043) 1099511627776 := root129_rup_cert (735127577043 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G013082P08LogUp = N3.frac (735127577043) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (735127577043 : Int) * 1099511627776 = (735127577043 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G013082P08LogArgument / pow2z q11EdgeS000G013082P08LogK)) = q11EdgeS000G013082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G013082P08LogY_exact : logCoordinate q11EdgeS000G013082P08LogDown = q11EdgeS000G013082P08LogY := by
  have hBridge1 : q11EdgeS000G013082P08LogDown = N3.frac (367563788521) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((367563788521 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-182192025367 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G013082P08LogDown - (1 : Rat)) = N3.frac (-182192025367) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((367563788521 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (917319602409 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G013082P08LogDown + (1 : Rat)) = N3.frac (917319602409) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (917319602409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (917319602409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-182192025367 : Int) * 549755813888 * (917319602409 : Int) = (-182192025367 : Int) * 549755813888 * (917319602409 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G013082P08LogDown - (1 : Rat)) / (q11EdgeS000G013082P08LogDown + (1 : Rat))) = N3.frac (-182192025367) (917319602409) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G013082P08LogDown = ((q11EdgeS000G013082P08LogDown - (1 : Rat)) / (q11EdgeS000G013082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G013082P08LogDown = N3.frac (-182192025367) (917319602409) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G013082P08LogY = N3.frac (-182192025367) (917319602409) := rfl
  have hInt23 : (917319602409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (917319602409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-182192025367 : Int) * 917319602409 = (-182192025367 : Int) * 917319602409 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G013082P08LogDown = q11EdgeS000G013082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G013082P08LogH0 : Rat := ((237544436301095613255857309988656304226823842599388652783772403489049372806357795882005406312013200582171616479485517084 : Rat) / 234387386395305708336762984832480737011010588914520289716480916132365093569064960318658194537846644204565879089347622445)
def q11EdgeS000G013082P08LogH1 : Rat := ((95109241814539691225092971163539874047952889875076812418829634567048217383774484415252514679551 : Rat) / 278543410004937309159909613727963078515320850236463505459875879088465345040094610050352619850845)
def q11EdgeS000G013082P08LogH2 : Rat := ((68128064370087384546434869099818442766108004969401453891459783304550624 : Rat) / 331017946188987005336785886940610126177984524593941564964527010668687245)
def q11EdgeS000G013082P08LogH3 : Rat := ((11595342245769169190937778278703025371125490715 : Rat) / 78675622372277891862717345503266415985878218329)
def q11EdgeS000G013082P08LogH4 : Rat := ((10723875633633928583612 : Rat) / 93497250329311759844809)
def q11EdgeS000G013082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G013082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G013082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G013082P08LogP1 : Rat := ((33193934107329571484689 : Rat) / 841475252963805838603281)
def q11EdgeS000G013082P08LogP2 : Rat := ((1101837261521737435741734268138966111761426721 : Rat) / 708080601350501026764456109529397743872903964961)
def q11EdgeS000G013082P08LogP3 : Rat := ((36574313455953013132331654944652945729625064171609744056400846974769 : Rat) / 595832303140176609606214596493098227120372144269094816936148619203637041)
def q11EdgeS000G013082P08LogP4 : Rat := ((1214045350877721615589881930646516270481083137374010259097648929291239798037474713452811841 : Rat) / 501378138008887156487837304710333541327577530425634309827776582359237621072170298090634715731521)
def q11EdgeS000G013082P08LogP5 : Rat := ((40298941380344900650948673403933990107861848948889771228702550543285245795447728635752077753796299026980129402449 : Rat) / 421897295511550275006173372698465326619819060046136521489665649038257168424316928573584750168123959568218582360825720401)
def q11EdgeS000G013082P08LogP6 : Rat := ((1337680404774305639083166919959671619068025529201834145781243145818696555593102286914405476071832511753481845059620637743309459322603361 : Rat) / 355016133465327313276455014162089974833604525638387138331589808540656504472596857089477967936719487031514678188859597394235142460260802467235681)
theorem q11EdgeS000G013082P08LogH6_exact : hsum (q11EdgeS000G013082P08LogY ^ 2) 6 0 = q11EdgeS000G013082P08LogH6 := by
  have hBridge1 : q11EdgeS000G013082P08LogY = N3.frac (-182192025367) (917319602409) := rfl
  have hInt2 : (917319602409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917319602409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841475252963805838603281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182192025367 : Int) * (-182192025367 : Int) * (841475252963805838603281 : Int) = (33193934107329571484689 : Int) * 917319602409 * 917319602409 := rfl
  have hBridge6 : (q11EdgeS000G013082P08LogY * q11EdgeS000G013082P08LogY) = N3.frac (33193934107329571484689) (841475252963805838603281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P08LogY ^ 2) = (q11EdgeS000G013082P08LogY * q11EdgeS000G013082P08LogY) := pow_two q11EdgeS000G013082P08LogY
  have hBridge8 : (q11EdgeS000G013082P08LogY ^ 2) = N3.frac (33193934107329571484689) (841475252963805838603281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G013082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G013082P08LogH5_exact : hsum (q11EdgeS000G013082P08LogY ^ 2) 5 1 = q11EdgeS000G013082P08LogH5 := by
  have hBridge1 : q11EdgeS000G013082P08LogY = N3.frac (-182192025367) (917319602409) := rfl
  have hInt2 : (917319602409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917319602409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841475252963805838603281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182192025367 : Int) * (-182192025367 : Int) * (841475252963805838603281 : Int) = (33193934107329571484689 : Int) * 917319602409 * 917319602409 := rfl
  have hBridge6 : (q11EdgeS000G013082P08LogY * q11EdgeS000G013082P08LogY) = N3.frac (33193934107329571484689) (841475252963805838603281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P08LogY ^ 2) = (q11EdgeS000G013082P08LogY * q11EdgeS000G013082P08LogY) := pow_two q11EdgeS000G013082P08LogY
  have hBridge8 : (q11EdgeS000G013082P08LogY ^ 2) = N3.frac (33193934107329571484689) (841475252963805838603281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (841475252963805838603281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33193934107329571484689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 841475252963805838603281 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G013082P08LogY ^ 2) * q11EdgeS000G013082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G013082P08LogY ^ 2) * q11EdgeS000G013082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G013082P08LogY ^ 2) * q11EdgeS000G013082P08LogH6)) = q11EdgeS000G013082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082P08LogY ^ 2) 5 0 q11EdgeS000G013082P08LogH6 q11EdgeS000G013082P08LogH5 q11EdgeS000G013082P08LogH6_exact hBridge32
theorem q11EdgeS000G013082P08LogH4_exact : hsum (q11EdgeS000G013082P08LogY ^ 2) 4 2 = q11EdgeS000G013082P08LogH4 := by
  have hBridge1 : q11EdgeS000G013082P08LogY = N3.frac (-182192025367) (917319602409) := rfl
  have hInt2 : (917319602409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917319602409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841475252963805838603281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182192025367 : Int) * (-182192025367 : Int) * (841475252963805838603281 : Int) = (33193934107329571484689 : Int) * 917319602409 * 917319602409 := rfl
  have hBridge6 : (q11EdgeS000G013082P08LogY * q11EdgeS000G013082P08LogY) = N3.frac (33193934107329571484689) (841475252963805838603281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P08LogY ^ 2) = (q11EdgeS000G013082P08LogY * q11EdgeS000G013082P08LogY) := pow_two q11EdgeS000G013082P08LogY
  have hBridge8 : (q11EdgeS000G013082P08LogY ^ 2) = N3.frac (33193934107329571484689) (841475252963805838603281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P08LogH4 = N3.frac (10723875633633928583612) (93497250329311759844809) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (841475252963805838603281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (841475252963805838603281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33193934107329571484689 : Int) * (1 : Int) * (841475252963805838603281 : Int) = (3017630373393597407699 : Int) * 841475252963805838603281 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G013082P08LogY ^ 2) * q11EdgeS000G013082P08LogH5) = N3.frac (3017630373393597407699) (841475252963805838603281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (841475252963805838603281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (93497250329311759844809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 841475252963805838603281 + (3017630373393597407699 : Int) * 9) * (93497250329311759844809 : Int) = (10723875633633928583612 : Int) * 9 * 841475252963805838603281 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G013082P08LogY ^ 2) * q11EdgeS000G013082P08LogH5)) = N3.frac (10723875633633928583612) (93497250329311759844809) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (93497250329311759844809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (93497250329311759844809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10723875633633928583612 : Int) * 93497250329311759844809 = (10723875633633928583612 : Int) * 93497250329311759844809 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G013082P08LogY ^ 2) * q11EdgeS000G013082P08LogH5)) = q11EdgeS000G013082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082P08LogY ^ 2) 4 1 q11EdgeS000G013082P08LogH5 q11EdgeS000G013082P08LogH4 q11EdgeS000G013082P08LogH5_exact hBridge32
theorem q11EdgeS000G013082P08LogH3_exact : hsum (q11EdgeS000G013082P08LogY ^ 2) 3 3 = q11EdgeS000G013082P08LogH3 := by
  have hBridge1 : q11EdgeS000G013082P08LogY = N3.frac (-182192025367) (917319602409) := rfl
  have hInt2 : (917319602409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917319602409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841475252963805838603281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182192025367 : Int) * (-182192025367 : Int) * (841475252963805838603281 : Int) = (33193934107329571484689 : Int) * 917319602409 * 917319602409 := rfl
  have hBridge6 : (q11EdgeS000G013082P08LogY * q11EdgeS000G013082P08LogY) = N3.frac (33193934107329571484689) (841475252963805838603281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P08LogY ^ 2) = (q11EdgeS000G013082P08LogY * q11EdgeS000G013082P08LogY) := pow_two q11EdgeS000G013082P08LogY
  have hBridge8 : (q11EdgeS000G013082P08LogY ^ 2) = N3.frac (33193934107329571484689) (841475252963805838603281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P08LogH3 = N3.frac (11595342245769169190937778278703025371125490715) (78675622372277891862717345503266415985878218329) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082P08LogH4 = N3.frac (10723875633633928583612) (93497250329311759844809) := rfl
  have hInt19 : (841475252963805838603281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (93497250329311759844809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (78675622372277891862717345503266415985878218329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33193934107329571484689 : Int) * (10723875633633928583612 : Int) * (78675622372277891862717345503266415985878218329 : Int) = (355967621158041781978157492522108801714316668 : Int) * 841475252963805838603281 * 93497250329311759844809 := rfl
  have hBridge23 : ((q11EdgeS000G013082P08LogY ^ 2) * q11EdgeS000G013082P08LogH4) = N3.frac (355967621158041781978157492522108801714316668) (78675622372277891862717345503266415985878218329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (78675622372277891862717345503266415985878218329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (78675622372277891862717345503266415985878218329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 78675622372277891862717345503266415985878218329 + (355967621158041781978157492522108801714316668 : Int) * 7) * (78675622372277891862717345503266415985878218329 : Int) = (11595342245769169190937778278703025371125490715 : Int) * 7 * 78675622372277891862717345503266415985878218329 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G013082P08LogY ^ 2) * q11EdgeS000G013082P08LogH4)) = N3.frac (11595342245769169190937778278703025371125490715) (78675622372277891862717345503266415985878218329) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (78675622372277891862717345503266415985878218329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (78675622372277891862717345503266415985878218329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11595342245769169190937778278703025371125490715 : Int) * 78675622372277891862717345503266415985878218329 = (11595342245769169190937778278703025371125490715 : Int) * 78675622372277891862717345503266415985878218329 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G013082P08LogY ^ 2) * q11EdgeS000G013082P08LogH4)) = q11EdgeS000G013082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082P08LogY ^ 2) 3 2 q11EdgeS000G013082P08LogH4 q11EdgeS000G013082P08LogH3 q11EdgeS000G013082P08LogH4_exact hBridge32
theorem q11EdgeS000G013082P08LogH2_exact : hsum (q11EdgeS000G013082P08LogY ^ 2) 2 4 = q11EdgeS000G013082P08LogH2 := by
  have hBridge1 : q11EdgeS000G013082P08LogY = N3.frac (-182192025367) (917319602409) := rfl
  have hInt2 : (917319602409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917319602409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841475252963805838603281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182192025367 : Int) * (-182192025367 : Int) * (841475252963805838603281 : Int) = (33193934107329571484689 : Int) * 917319602409 * 917319602409 := rfl
  have hBridge6 : (q11EdgeS000G013082P08LogY * q11EdgeS000G013082P08LogY) = N3.frac (33193934107329571484689) (841475252963805838603281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P08LogY ^ 2) = (q11EdgeS000G013082P08LogY * q11EdgeS000G013082P08LogY) := pow_two q11EdgeS000G013082P08LogY
  have hBridge8 : (q11EdgeS000G013082P08LogY ^ 2) = N3.frac (33193934107329571484689) (841475252963805838603281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P08LogH2 = N3.frac (68128064370087384546434869099818442766108004969401453891459783304550624) (331017946188987005336785886940610126177984524593941564964527010668687245) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082P08LogH3 = N3.frac (11595342245769169190937778278703025371125490715) (78675622372277891862717345503266415985878218329) := rfl
  have hInt19 : (841475252963805838603281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (78675622372277891862717345503266415985878218329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (66203589237797401067357177388122025235596904918788312992905402133737449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33193934107329571484689 : Int) * (11595342245769169190937778278703025371125490715 : Int) * (66203589237797401067357177388122025235596904918788312992905402133737449 : Int) = (384895026457996695815538342339283506102220010122628179710876234162635 : Int) * 841475252963805838603281 * 78675622372277891862717345503266415985878218329 := rfl
  have hBridge23 : ((q11EdgeS000G013082P08LogY ^ 2) * q11EdgeS000G013082P08LogH3) = N3.frac (384895026457996695815538342339283506102220010122628179710876234162635) (66203589237797401067357177388122025235596904918788312992905402133737449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (66203589237797401067357177388122025235596904918788312992905402133737449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (331017946188987005336785886940610126177984524593941564964527010668687245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 66203589237797401067357177388122025235596904918788312992905402133737449 + (384895026457996695815538342339283506102220010122628179710876234162635 : Int) * 5) * (331017946188987005336785886940610126177984524593941564964527010668687245 : Int) = (68128064370087384546434869099818442766108004969401453891459783304550624 : Int) * 5 * 66203589237797401067357177388122025235596904918788312992905402133737449 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G013082P08LogY ^ 2) * q11EdgeS000G013082P08LogH3)) = N3.frac (68128064370087384546434869099818442766108004969401453891459783304550624) (331017946188987005336785886940610126177984524593941564964527010668687245) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (331017946188987005336785886940610126177984524593941564964527010668687245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (331017946188987005336785886940610126177984524593941564964527010668687245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (68128064370087384546434869099818442766108004969401453891459783304550624 : Int) * 331017946188987005336785886940610126177984524593941564964527010668687245 = (68128064370087384546434869099818442766108004969401453891459783304550624 : Int) * 331017946188987005336785886940610126177984524593941564964527010668687245 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G013082P08LogY ^ 2) * q11EdgeS000G013082P08LogH3)) = q11EdgeS000G013082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082P08LogY ^ 2) 2 3 q11EdgeS000G013082P08LogH3 q11EdgeS000G013082P08LogH2 q11EdgeS000G013082P08LogH3_exact hBridge32
theorem q11EdgeS000G013082P08LogH1_exact : hsum (q11EdgeS000G013082P08LogY ^ 2) 1 5 = q11EdgeS000G013082P08LogH1 := by
  have hBridge1 : q11EdgeS000G013082P08LogY = N3.frac (-182192025367) (917319602409) := rfl
  have hInt2 : (917319602409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917319602409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841475252963805838603281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182192025367 : Int) * (-182192025367 : Int) * (841475252963805838603281 : Int) = (33193934107329571484689 : Int) * 917319602409 * 917319602409 := rfl
  have hBridge6 : (q11EdgeS000G013082P08LogY * q11EdgeS000G013082P08LogY) = N3.frac (33193934107329571484689) (841475252963805838603281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P08LogY ^ 2) = (q11EdgeS000G013082P08LogY * q11EdgeS000G013082P08LogY) := pow_two q11EdgeS000G013082P08LogY
  have hBridge8 : (q11EdgeS000G013082P08LogY ^ 2) = N3.frac (33193934107329571484689) (841475252963805838603281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P08LogH1 = N3.frac (95109241814539691225092971163539874047952889875076812418829634567048217383774484415252514679551) (278543410004937309159909613727963078515320850236463505459875879088465345040094610050352619850845) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082P08LogH2 = N3.frac (68128064370087384546434869099818442766108004969401453891459783304550624) (331017946188987005336785886940610126177984524593941564964527010668687245) := rfl
  have hInt19 : (841475252963805838603281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (331017946188987005336785886940610126177984524593941564964527010668687245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (278543410004937309159909613727963078515320850236463505459875879088465345040094610050352619850845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33193934107329571484689 : Int) * (68128064370087384546434869099818442766108004969401453891459783304550624 : Int) * (278543410004937309159909613727963078515320850236463505459875879088465345040094610050352619850845 : Int) = (2261438479560588171789766587552181209512606462922310598871008204226435703742947731801641395936 : Int) * 841475252963805838603281 * 331017946188987005336785886940610126177984524593941564964527010668687245 := rfl
  have hBridge23 : ((q11EdgeS000G013082P08LogY ^ 2) * q11EdgeS000G013082P08LogH2) = N3.frac (2261438479560588171789766587552181209512606462922310598871008204226435703742947731801641395936) (278543410004937309159909613727963078515320850236463505459875879088465345040094610050352619850845) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (278543410004937309159909613727963078515320850236463505459875879088465345040094610050352619850845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (278543410004937309159909613727963078515320850236463505459875879088465345040094610050352619850845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 278543410004937309159909613727963078515320850236463505459875879088465345040094610050352619850845 + (2261438479560588171789766587552181209512606462922310598871008204226435703742947731801641395936 : Int) * 3) * (278543410004937309159909613727963078515320850236463505459875879088465345040094610050352619850845 : Int) = (95109241814539691225092971163539874047952889875076812418829634567048217383774484415252514679551 : Int) * 3 * 278543410004937309159909613727963078515320850236463505459875879088465345040094610050352619850845 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G013082P08LogY ^ 2) * q11EdgeS000G013082P08LogH2)) = N3.frac (95109241814539691225092971163539874047952889875076812418829634567048217383774484415252514679551) (278543410004937309159909613727963078515320850236463505459875879088465345040094610050352619850845) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (278543410004937309159909613727963078515320850236463505459875879088465345040094610050352619850845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (278543410004937309159909613727963078515320850236463505459875879088465345040094610050352619850845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (95109241814539691225092971163539874047952889875076812418829634567048217383774484415252514679551 : Int) * 278543410004937309159909613727963078515320850236463505459875879088465345040094610050352619850845 = (95109241814539691225092971163539874047952889875076812418829634567048217383774484415252514679551 : Int) * 278543410004937309159909613727963078515320850236463505459875879088465345040094610050352619850845 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G013082P08LogY ^ 2) * q11EdgeS000G013082P08LogH2)) = q11EdgeS000G013082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082P08LogY ^ 2) 1 4 q11EdgeS000G013082P08LogH2 q11EdgeS000G013082P08LogH1 q11EdgeS000G013082P08LogH2_exact hBridge32
theorem q11EdgeS000G013082P08LogH0_exact : hsum (q11EdgeS000G013082P08LogY ^ 2) 0 6 = q11EdgeS000G013082P08LogH0 := by
  have hBridge1 : q11EdgeS000G013082P08LogY = N3.frac (-182192025367) (917319602409) := rfl
  have hInt2 : (917319602409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917319602409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841475252963805838603281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182192025367 : Int) * (-182192025367 : Int) * (841475252963805838603281 : Int) = (33193934107329571484689 : Int) * 917319602409 * 917319602409 := rfl
  have hBridge6 : (q11EdgeS000G013082P08LogY * q11EdgeS000G013082P08LogY) = N3.frac (33193934107329571484689) (841475252963805838603281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P08LogY ^ 2) = (q11EdgeS000G013082P08LogY * q11EdgeS000G013082P08LogY) := pow_two q11EdgeS000G013082P08LogY
  have hBridge8 : (q11EdgeS000G013082P08LogY ^ 2) = N3.frac (33193934107329571484689) (841475252963805838603281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P08LogH0 = N3.frac (237544436301095613255857309988656304226823842599388652783772403489049372806357795882005406312013200582171616479485517084) (234387386395305708336762984832480737011010588914520289716480916132365093569064960318658194537846644204565879089347622445) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082P08LogH1 = N3.frac (95109241814539691225092971163539874047952889875076812418829634567048217383774484415252514679551) (278543410004937309159909613727963078515320850236463505459875879088465345040094610050352619850845) := rfl
  have hInt19 : (841475252963805838603281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (278543410004937309159909613727963078515320850236463505459875879088465345040094610050352619850845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (234387386395305708336762984832480737011010588914520289716480916132365093569064960318658194537846644204565879089347622445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33193934107329571484689 : Int) * (95109241814539691225092971163539874047952889875076812418829634567048217383774484415252514679551 : Int) * (234387386395305708336762984832480737011010588914520289716480916132365093569064960318658194537846644204565879089347622445 : Int) = (3157049905789904919094325156175567215813253684868363067291487356684279237292835563347211774166556377605737390137894639 : Int) * 841475252963805838603281 * 278543410004937309159909613727963078515320850236463505459875879088465345040094610050352619850845 := rfl
  have hBridge23 : ((q11EdgeS000G013082P08LogY ^ 2) * q11EdgeS000G013082P08LogH1) = N3.frac (3157049905789904919094325156175567215813253684868363067291487356684279237292835563347211774166556377605737390137894639) (234387386395305708336762984832480737011010588914520289716480916132365093569064960318658194537846644204565879089347622445) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (234387386395305708336762984832480737011010588914520289716480916132365093569064960318658194537846644204565879089347622445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (234387386395305708336762984832480737011010588914520289716480916132365093569064960318658194537846644204565879089347622445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 234387386395305708336762984832480737011010588914520289716480916132365093569064960318658194537846644204565879089347622445 + (3157049905789904919094325156175567215813253684868363067291487356684279237292835563347211774166556377605737390137894639 : Int) * 1) * (234387386395305708336762984832480737011010588914520289716480916132365093569064960318658194537846644204565879089347622445 : Int) = (237544436301095613255857309988656304226823842599388652783772403489049372806357795882005406312013200582171616479485517084 : Int) * 1 * 234387386395305708336762984832480737011010588914520289716480916132365093569064960318658194537846644204565879089347622445 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G013082P08LogY ^ 2) * q11EdgeS000G013082P08LogH1)) = N3.frac (237544436301095613255857309988656304226823842599388652783772403489049372806357795882005406312013200582171616479485517084) (234387386395305708336762984832480737011010588914520289716480916132365093569064960318658194537846644204565879089347622445) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (234387386395305708336762984832480737011010588914520289716480916132365093569064960318658194537846644204565879089347622445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (234387386395305708336762984832480737011010588914520289716480916132365093569064960318658194537846644204565879089347622445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (237544436301095613255857309988656304226823842599388652783772403489049372806357795882005406312013200582171616479485517084 : Int) * 234387386395305708336762984832480737011010588914520289716480916132365093569064960318658194537846644204565879089347622445 = (237544436301095613255857309988656304226823842599388652783772403489049372806357795882005406312013200582171616479485517084 : Int) * 234387386395305708336762984832480737011010588914520289716480916132365093569064960318658194537846644204565879089347622445 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G013082P08LogY ^ 2) * q11EdgeS000G013082P08LogH1)) = q11EdgeS000G013082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082P08LogY ^ 2) 0 5 q11EdgeS000G013082P08LogH1 q11EdgeS000G013082P08LogH0 q11EdgeS000G013082P08LogH1_exact hBridge32
theorem q11EdgeS000G013082P08LogP0_exact : (q11EdgeS000G013082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G013082P08LogP0 := by
  have hBridge1 : q11EdgeS000G013082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G013082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G013082P08LogP1_exact : (q11EdgeS000G013082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G013082P08LogP1 := by
  have hBridge1 : q11EdgeS000G013082P08LogP1 = N3.frac (33193934107329571484689) (841475252963805838603281) := rfl
  have hBridge2 : q11EdgeS000G013082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G013082P08LogY = N3.frac (-182192025367) (917319602409) := rfl
  have hInt4 : (917319602409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917319602409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841475252963805838603281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182192025367 : Int) * (-182192025367 : Int) * (841475252963805838603281 : Int) = (33193934107329571484689 : Int) * 917319602409 * 917319602409 := rfl
  have hBridge8 : (q11EdgeS000G013082P08LogY * q11EdgeS000G013082P08LogY) = N3.frac (33193934107329571484689) (841475252963805838603281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P08LogY ^ 2) = (q11EdgeS000G013082P08LogY * q11EdgeS000G013082P08LogY) := pow_two q11EdgeS000G013082P08LogY
  have hBridge10 : (q11EdgeS000G013082P08LogY ^ 2) = N3.frac (33193934107329571484689) (841475252963805838603281) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841475252963805838603281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (841475252963805838603281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (33193934107329571484689 : Int) * (841475252963805838603281 : Int) = (33193934107329571484689 : Int) * 1 * 841475252963805838603281 := rfl
  have hBridge15 : (q11EdgeS000G013082P08LogP0 * (q11EdgeS000G013082P08LogY ^ 2)) = N3.frac (33193934107329571484689) (841475252963805838603281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (841475252963805838603281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (841475252963805838603281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33193934107329571484689 : Int) * 841475252963805838603281 = (33193934107329571484689 : Int) * 841475252963805838603281 := rfl
  have hBridge19 : (q11EdgeS000G013082P08LogP0 * (q11EdgeS000G013082P08LogY ^ 2)) = q11EdgeS000G013082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P08LogY ^ 2) 0 q11EdgeS000G013082P08LogP0 q11EdgeS000G013082P08LogP1 q11EdgeS000G013082P08LogP0_exact hBridge19
theorem q11EdgeS000G013082P08LogP2_exact : (q11EdgeS000G013082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G013082P08LogP2 := by
  have hBridge1 : q11EdgeS000G013082P08LogP2 = N3.frac (1101837261521737435741734268138966111761426721) (708080601350501026764456109529397743872903964961) := rfl
  have hBridge2 : q11EdgeS000G013082P08LogP1 = N3.frac (33193934107329571484689) (841475252963805838603281) := rfl
  have hBridge3 : q11EdgeS000G013082P08LogY = N3.frac (-182192025367) (917319602409) := rfl
  have hInt4 : (917319602409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917319602409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841475252963805838603281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182192025367 : Int) * (-182192025367 : Int) * (841475252963805838603281 : Int) = (33193934107329571484689 : Int) * 917319602409 * 917319602409 := rfl
  have hBridge8 : (q11EdgeS000G013082P08LogY * q11EdgeS000G013082P08LogY) = N3.frac (33193934107329571484689) (841475252963805838603281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P08LogY ^ 2) = (q11EdgeS000G013082P08LogY * q11EdgeS000G013082P08LogY) := pow_two q11EdgeS000G013082P08LogY
  have hBridge10 : (q11EdgeS000G013082P08LogY ^ 2) = N3.frac (33193934107329571484689) (841475252963805838603281) := hBridge9.trans hBridge8
  have hInt11 : (841475252963805838603281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841475252963805838603281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (708080601350501026764456109529397743872903964961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33193934107329571484689 : Int) * (33193934107329571484689 : Int) * (708080601350501026764456109529397743872903964961 : Int) = (1101837261521737435741734268138966111761426721 : Int) * 841475252963805838603281 * 841475252963805838603281 := rfl
  have hBridge15 : (q11EdgeS000G013082P08LogP1 * (q11EdgeS000G013082P08LogY ^ 2)) = N3.frac (1101837261521737435741734268138966111761426721) (708080601350501026764456109529397743872903964961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (708080601350501026764456109529397743872903964961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (708080601350501026764456109529397743872903964961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1101837261521737435741734268138966111761426721 : Int) * 708080601350501026764456109529397743872903964961 = (1101837261521737435741734268138966111761426721 : Int) * 708080601350501026764456109529397743872903964961 := rfl
  have hBridge19 : (q11EdgeS000G013082P08LogP1 * (q11EdgeS000G013082P08LogY ^ 2)) = q11EdgeS000G013082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P08LogY ^ 2) 1 q11EdgeS000G013082P08LogP1 q11EdgeS000G013082P08LogP2 q11EdgeS000G013082P08LogP1_exact hBridge19
theorem q11EdgeS000G013082P08LogP3_exact : (q11EdgeS000G013082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G013082P08LogP3 := by
  have hBridge1 : q11EdgeS000G013082P08LogP3 = N3.frac (36574313455953013132331654944652945729625064171609744056400846974769) (595832303140176609606214596493098227120372144269094816936148619203637041) := rfl
  have hBridge2 : q11EdgeS000G013082P08LogP2 = N3.frac (1101837261521737435741734268138966111761426721) (708080601350501026764456109529397743872903964961) := rfl
  have hBridge3 : q11EdgeS000G013082P08LogY = N3.frac (-182192025367) (917319602409) := rfl
  have hInt4 : (917319602409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917319602409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841475252963805838603281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182192025367 : Int) * (-182192025367 : Int) * (841475252963805838603281 : Int) = (33193934107329571484689 : Int) * 917319602409 * 917319602409 := rfl
  have hBridge8 : (q11EdgeS000G013082P08LogY * q11EdgeS000G013082P08LogY) = N3.frac (33193934107329571484689) (841475252963805838603281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P08LogY ^ 2) = (q11EdgeS000G013082P08LogY * q11EdgeS000G013082P08LogY) := pow_two q11EdgeS000G013082P08LogY
  have hBridge10 : (q11EdgeS000G013082P08LogY ^ 2) = N3.frac (33193934107329571484689) (841475252963805838603281) := hBridge9.trans hBridge8
  have hInt11 : (708080601350501026764456109529397743872903964961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841475252963805838603281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (595832303140176609606214596493098227120372144269094816936148619203637041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1101837261521737435741734268138966111761426721 : Int) * (33193934107329571484689 : Int) * (595832303140176609606214596493098227120372144269094816936148619203637041 : Int) = (36574313455953013132331654944652945729625064171609744056400846974769 : Int) * 708080601350501026764456109529397743872903964961 * 841475252963805838603281 := rfl
  have hBridge15 : (q11EdgeS000G013082P08LogP2 * (q11EdgeS000G013082P08LogY ^ 2)) = N3.frac (36574313455953013132331654944652945729625064171609744056400846974769) (595832303140176609606214596493098227120372144269094816936148619203637041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (595832303140176609606214596493098227120372144269094816936148619203637041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (595832303140176609606214596493098227120372144269094816936148619203637041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36574313455953013132331654944652945729625064171609744056400846974769 : Int) * 595832303140176609606214596493098227120372144269094816936148619203637041 = (36574313455953013132331654944652945729625064171609744056400846974769 : Int) * 595832303140176609606214596493098227120372144269094816936148619203637041 := rfl
  have hBridge19 : (q11EdgeS000G013082P08LogP2 * (q11EdgeS000G013082P08LogY ^ 2)) = q11EdgeS000G013082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P08LogY ^ 2) 2 q11EdgeS000G013082P08LogP2 q11EdgeS000G013082P08LogP3 q11EdgeS000G013082P08LogP2_exact hBridge19
theorem q11EdgeS000G013082P08LogP4_exact : (q11EdgeS000G013082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G013082P08LogP4 := by
  have hBridge1 : q11EdgeS000G013082P08LogP4 = N3.frac (1214045350877721615589881930646516270481083137374010259097648929291239798037474713452811841) (501378138008887156487837304710333541327577530425634309827776582359237621072170298090634715731521) := rfl
  have hBridge2 : q11EdgeS000G013082P08LogP3 = N3.frac (36574313455953013132331654944652945729625064171609744056400846974769) (595832303140176609606214596493098227120372144269094816936148619203637041) := rfl
  have hBridge3 : q11EdgeS000G013082P08LogY = N3.frac (-182192025367) (917319602409) := rfl
  have hInt4 : (917319602409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917319602409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841475252963805838603281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182192025367 : Int) * (-182192025367 : Int) * (841475252963805838603281 : Int) = (33193934107329571484689 : Int) * 917319602409 * 917319602409 := rfl
  have hBridge8 : (q11EdgeS000G013082P08LogY * q11EdgeS000G013082P08LogY) = N3.frac (33193934107329571484689) (841475252963805838603281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P08LogY ^ 2) = (q11EdgeS000G013082P08LogY * q11EdgeS000G013082P08LogY) := pow_two q11EdgeS000G013082P08LogY
  have hBridge10 : (q11EdgeS000G013082P08LogY ^ 2) = N3.frac (33193934107329571484689) (841475252963805838603281) := hBridge9.trans hBridge8
  have hInt11 : (595832303140176609606214596493098227120372144269094816936148619203637041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841475252963805838603281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (501378138008887156487837304710333541327577530425634309827776582359237621072170298090634715731521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36574313455953013132331654944652945729625064171609744056400846974769 : Int) * (33193934107329571484689 : Int) * (501378138008887156487837304710333541327577530425634309827776582359237621072170298090634715731521 : Int) = (1214045350877721615589881930646516270481083137374010259097648929291239798037474713452811841 : Int) * 595832303140176609606214596493098227120372144269094816936148619203637041 * 841475252963805838603281 := rfl
  have hBridge15 : (q11EdgeS000G013082P08LogP3 * (q11EdgeS000G013082P08LogY ^ 2)) = N3.frac (1214045350877721615589881930646516270481083137374010259097648929291239798037474713452811841) (501378138008887156487837304710333541327577530425634309827776582359237621072170298090634715731521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (501378138008887156487837304710333541327577530425634309827776582359237621072170298090634715731521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (501378138008887156487837304710333541327577530425634309827776582359237621072170298090634715731521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1214045350877721615589881930646516270481083137374010259097648929291239798037474713452811841 : Int) * 501378138008887156487837304710333541327577530425634309827776582359237621072170298090634715731521 = (1214045350877721615589881930646516270481083137374010259097648929291239798037474713452811841 : Int) * 501378138008887156487837304710333541327577530425634309827776582359237621072170298090634715731521 := rfl
  have hBridge19 : (q11EdgeS000G013082P08LogP3 * (q11EdgeS000G013082P08LogY ^ 2)) = q11EdgeS000G013082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P08LogY ^ 2) 3 q11EdgeS000G013082P08LogP3 q11EdgeS000G013082P08LogP4 q11EdgeS000G013082P08LogP3_exact hBridge19
theorem q11EdgeS000G013082P08LogP5_exact : (q11EdgeS000G013082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G013082P08LogP5 := by
  have hBridge1 : q11EdgeS000G013082P08LogP5 = N3.frac (40298941380344900650948673403933990107861848948889771228702550543285245795447728635752077753796299026980129402449) (421897295511550275006173372698465326619819060046136521489665649038257168424316928573584750168123959568218582360825720401) := rfl
  have hBridge2 : q11EdgeS000G013082P08LogP4 = N3.frac (1214045350877721615589881930646516270481083137374010259097648929291239798037474713452811841) (501378138008887156487837304710333541327577530425634309827776582359237621072170298090634715731521) := rfl
  have hBridge3 : q11EdgeS000G013082P08LogY = N3.frac (-182192025367) (917319602409) := rfl
  have hInt4 : (917319602409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917319602409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841475252963805838603281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182192025367 : Int) * (-182192025367 : Int) * (841475252963805838603281 : Int) = (33193934107329571484689 : Int) * 917319602409 * 917319602409 := rfl
  have hBridge8 : (q11EdgeS000G013082P08LogY * q11EdgeS000G013082P08LogY) = N3.frac (33193934107329571484689) (841475252963805838603281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P08LogY ^ 2) = (q11EdgeS000G013082P08LogY * q11EdgeS000G013082P08LogY) := pow_two q11EdgeS000G013082P08LogY
  have hBridge10 : (q11EdgeS000G013082P08LogY ^ 2) = N3.frac (33193934107329571484689) (841475252963805838603281) := hBridge9.trans hBridge8
  have hInt11 : (501378138008887156487837304710333541327577530425634309827776582359237621072170298090634715731521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841475252963805838603281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (421897295511550275006173372698465326619819060046136521489665649038257168424316928573584750168123959568218582360825720401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1214045350877721615589881930646516270481083137374010259097648929291239798037474713452811841 : Int) * (33193934107329571484689 : Int) * (421897295511550275006173372698465326619819060046136521489665649038257168424316928573584750168123959568218582360825720401 : Int) = (40298941380344900650948673403933990107861848948889771228702550543285245795447728635752077753796299026980129402449 : Int) * 501378138008887156487837304710333541327577530425634309827776582359237621072170298090634715731521 * 841475252963805838603281 := rfl
  have hBridge15 : (q11EdgeS000G013082P08LogP4 * (q11EdgeS000G013082P08LogY ^ 2)) = N3.frac (40298941380344900650948673403933990107861848948889771228702550543285245795447728635752077753796299026980129402449) (421897295511550275006173372698465326619819060046136521489665649038257168424316928573584750168123959568218582360825720401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (421897295511550275006173372698465326619819060046136521489665649038257168424316928573584750168123959568218582360825720401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (421897295511550275006173372698465326619819060046136521489665649038257168424316928573584750168123959568218582360825720401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40298941380344900650948673403933990107861848948889771228702550543285245795447728635752077753796299026980129402449 : Int) * 421897295511550275006173372698465326619819060046136521489665649038257168424316928573584750168123959568218582360825720401 = (40298941380344900650948673403933990107861848948889771228702550543285245795447728635752077753796299026980129402449 : Int) * 421897295511550275006173372698465326619819060046136521489665649038257168424316928573584750168123959568218582360825720401 := rfl
  have hBridge19 : (q11EdgeS000G013082P08LogP4 * (q11EdgeS000G013082P08LogY ^ 2)) = q11EdgeS000G013082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P08LogY ^ 2) 4 q11EdgeS000G013082P08LogP4 q11EdgeS000G013082P08LogP5 q11EdgeS000G013082P08LogP4_exact hBridge19
theorem q11EdgeS000G013082P08LogP6_exact : (q11EdgeS000G013082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G013082P08LogP6 := by
  have hBridge1 : q11EdgeS000G013082P08LogP6 = N3.frac (1337680404774305639083166919959671619068025529201834145781243145818696555593102286914405476071832511753481845059620637743309459322603361) (355016133465327313276455014162089974833604525638387138331589808540656504472596857089477967936719487031514678188859597394235142460260802467235681) := rfl
  have hBridge2 : q11EdgeS000G013082P08LogP5 = N3.frac (40298941380344900650948673403933990107861848948889771228702550543285245795447728635752077753796299026980129402449) (421897295511550275006173372698465326619819060046136521489665649038257168424316928573584750168123959568218582360825720401) := rfl
  have hBridge3 : q11EdgeS000G013082P08LogY = N3.frac (-182192025367) (917319602409) := rfl
  have hInt4 : (917319602409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917319602409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841475252963805838603281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182192025367 : Int) * (-182192025367 : Int) * (841475252963805838603281 : Int) = (33193934107329571484689 : Int) * 917319602409 * 917319602409 := rfl
  have hBridge8 : (q11EdgeS000G013082P08LogY * q11EdgeS000G013082P08LogY) = N3.frac (33193934107329571484689) (841475252963805838603281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P08LogY ^ 2) = (q11EdgeS000G013082P08LogY * q11EdgeS000G013082P08LogY) := pow_two q11EdgeS000G013082P08LogY
  have hBridge10 : (q11EdgeS000G013082P08LogY ^ 2) = N3.frac (33193934107329571484689) (841475252963805838603281) := hBridge9.trans hBridge8
  have hInt11 : (421897295511550275006173372698465326619819060046136521489665649038257168424316928573584750168123959568218582360825720401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841475252963805838603281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (355016133465327313276455014162089974833604525638387138331589808540656504472596857089477967936719487031514678188859597394235142460260802467235681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40298941380344900650948673403933990107861848948889771228702550543285245795447728635752077753796299026980129402449 : Int) * (33193934107329571484689 : Int) * (355016133465327313276455014162089974833604525638387138331589808540656504472596857089477967936719487031514678188859597394235142460260802467235681 : Int) = (1337680404774305639083166919959671619068025529201834145781243145818696555593102286914405476071832511753481845059620637743309459322603361 : Int) * 421897295511550275006173372698465326619819060046136521489665649038257168424316928573584750168123959568218582360825720401 * 841475252963805838603281 := rfl
  have hBridge15 : (q11EdgeS000G013082P08LogP5 * (q11EdgeS000G013082P08LogY ^ 2)) = N3.frac (1337680404774305639083166919959671619068025529201834145781243145818696555593102286914405476071832511753481845059620637743309459322603361) (355016133465327313276455014162089974833604525638387138331589808540656504472596857089477967936719487031514678188859597394235142460260802467235681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (355016133465327313276455014162089974833604525638387138331589808540656504472596857089477967936719487031514678188859597394235142460260802467235681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (355016133465327313276455014162089974833604525638387138331589808540656504472596857089477967936719487031514678188859597394235142460260802467235681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1337680404774305639083166919959671619068025529201834145781243145818696555593102286914405476071832511753481845059620637743309459322603361 : Int) * 355016133465327313276455014162089974833604525638387138331589808540656504472596857089477967936719487031514678188859597394235142460260802467235681 = (1337680404774305639083166919959671619068025529201834145781243145818696555593102286914405476071832511753481845059620637743309459322603361 : Int) * 355016133465327313276455014162089974833604525638387138331589808540656504472596857089477967936719487031514678188859597394235142460260802467235681 := rfl
  have hBridge19 : (q11EdgeS000G013082P08LogP5 * (q11EdgeS000G013082P08LogY ^ 2)) = q11EdgeS000G013082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P08LogY ^ 2) 5 q11EdgeS000G013082P08LogP5 q11EdgeS000G013082P08LogP6 q11EdgeS000G013082P08LogP5_exact hBridge19
def q11EdgeS000G013082P08LogPositive : QI := ⟨((39935616373 : Rat) / 137438953472), ((319484934413 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G013082P08LogPositive_exact : logPos q11EdgeS000G013082P08LogArgument q11EdgeS000G013082P08LogK = q11EdgeS000G013082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G013082P08LogArgument q11EdgeS000G013082P08LogK q11EdgeS000G013082P08LogDown q11EdgeS000G013082P08LogUp q11EdgeS000G013082P08LogY q11EdgeS000G013082P08LogH0 q11EdgeS000G013082P08LogP6 q11EdgeS000G013082P08LogPositive
    q11EdgeS000G013082P08LogDown_exact q11EdgeS000G013082P08LogUp_exact q11EdgeS000G013082P08LogY_exact q11EdgeS000G013082P08LogH0_exact q11EdgeS000G013082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082P08LogDown = N3.frac (367563788521) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G013082P08LogUp = N3.frac (735127577043) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G013082P08LogY = N3.frac (-182192025367) (917319602409) := rfl
  have hBridge7 : q11EdgeS000G013082P08LogH0 = N3.frac (237544436301095613255857309988656304226823842599388652783772403489049372806357795882005406312013200582171616479485517084) (234387386395305708336762984832480737011010588914520289716480916132365093569064960318658194537846644204565879089347622445) := rfl
  have hBridge8 : q11EdgeS000G013082P08LogP6 = N3.frac (1337680404774305639083166919959671619068025529201834145781243145818696555593102286914405476071832511753481845059620637743309459322603361) (355016133465327313276455014162089974833604525638387138331589808540656504472596857089477967936719487031514678188859597394235142460260802467235681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (367563788521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 367563788520 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G013082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (917319602409 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 917319602408 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-182192025367 : Int) * 1 < (0 : Int) * 917319602409 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 182192025366 rfl
  have hBridge16 : q11EdgeS000G013082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G013082P08LogY) = N3.frac (182192025367) (917319602409) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-182192025367) (917319602409))
  have hInt18 : (917319602409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (234387386395305708336762984832480737011010588914520289716480916132365093569064960318658194537846644204565879089347622445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (215008144097826488075487537924599327144091524478356695049685765321177221649604752181404896957827259164747256268687928008436844470005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-182192025367 : Int) * (237544436301095613255857309988656304226823842599388652783772403489049372806357795882005406312013200582171616479485517084 : Int) * (215008144097826488075487537924599327144091524478356695049685765321177221649604752181404896957827259164747256268687928008436844470005 : Int) = (-43278701964358927620203576482785651861937958852708232646673016902431442637051379526212537125629450957305870317577820563677239869828 : Int) * 917319602409 * 234387386395305708336762984832480737011010588914520289716480916132365093569064960318658194537846644204565879089347622445 := rfl
  have hBridge22 : (q11EdgeS000G013082P08LogY * q11EdgeS000G013082P08LogH0) = N3.frac (-43278701964358927620203576482785651861937958852708232646673016902431442637051379526212537125629450957305870317577820563677239869828) (215008144097826488075487537924599327144091524478356695049685765321177221649604752181404896957827259164747256268687928008436844470005) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (215008144097826488075487537924599327144091524478356695049685765321177221649604752181404896957827259164747256268687928008436844470005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (215008144097826488075487537924599327144091524478356695049685765321177221649604752181404896957827259164747256268687928008436844470005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-43278701964358927620203576482785651861937958852708232646673016902431442637051379526212537125629450957305870317577820563677239869828 : Int) * (215008144097826488075487537924599327144091524478356695049685765321177221649604752181404896957827259164747256268687928008436844470005 : Int) = (-86557403928717855240407152965571303723875917705416465293346033804862885274102759052425074251258901914611740635155641127354479739656 : Int) * 1 * 215008144097826488075487537924599327144091524478356695049685765321177221649604752181404896957827259164747256268687928008436844470005 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G013082P08LogY * q11EdgeS000G013082P08LogH0)) = N3.frac (-86557403928717855240407152965571303723875917705416465293346033804862885274102759052425074251258901914611740635155641127354479739656) (215008144097826488075487537924599327144091524478356695049685765321177221649604752181404896957827259164747256268687928008436844470005) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (917319602409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (355016133465327313276455014162089974833604525638387138331589808540656504472596857089477967936719487031514678188859597394235142460260802467235681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (325663258399194530401805900692142839994846919390948336642353246775391457194642279181062922485076769915511476249252270094803593310301913401691921144218355529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (182192025367 : Int) * (1337680404774305639083166919959671619068025529201834145781243145818696555593102286914405476071832511753481845059620637743309459322603361 : Int) * (325663258399194530401805900692142839994846919390948336642353246775391457194642279181062922485076769915511476249252270094803593310301913401691921144218355529 : Int) = (243714702239579120905651494103987750238231668114944165951103027255794842839494017587735074654203020495565689965676366859125754647434806183791458487 : Int) * 917319602409 * 355016133465327313276455014162089974833604525638387138331589808540656504472596857089477967936719487031514678188859597394235142460260802467235681 := rfl
  have hBridge32 : ((-q11EdgeS000G013082P08LogY) * q11EdgeS000G013082P08LogP6) = N3.frac (243714702239579120905651494103987750238231668114944165951103027255794842839494017587735074654203020495565689965676366859125754647434806183791458487) (325663258399194530401805900692142839994846919390948336642353246775391457194642279181062922485076769915511476249252270094803593310301913401691921144218355529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (917319602409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (917319602409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (841475252963805838603281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-182192025367 : Int) * (-182192025367 : Int) * (841475252963805838603281 : Int) = (33193934107329571484689 : Int) * 917319602409 * 917319602409 := rfl
  have hBridge37 : (q11EdgeS000G013082P08LogY * q11EdgeS000G013082P08LogY) = N3.frac (33193934107329571484689) (841475252963805838603281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G013082P08LogY ^ 2) = (q11EdgeS000G013082P08LogY * q11EdgeS000G013082P08LogY) := pow_two q11EdgeS000G013082P08LogY
  have hBridge39 : (q11EdgeS000G013082P08LogY ^ 2) = N3.frac (33193934107329571484689) (841475252963805838603281) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (841475252963805838603281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (841475252963805838603281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 841475252963805838603281 - (33193934107329571484689 : Int) * 1) * (841475252963805838603281 : Int) = (808281318856476267118592 : Int) * 1 * 841475252963805838603281 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G013082P08LogY ^ 2)) = N3.frac (808281318856476267118592) (841475252963805838603281) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (325663258399194530401805900692142839994846919390948336642353246775391457194642279181062922485076769915511476249252270094803593310301913401691921144218355529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (841475252963805838603281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (312816719297294077273144397625119666987645011077538995621212854358140810220111256714786182007095712935999175001246366105882211913642524427412832635299299328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (808281318856476267118592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (243714702239579120905651494103987750238231668114944165951103027255794842839494017587735074654203020495565689965676366859125754647434806183791458487 : Int) * 841475252963805838603281 * (312816719297294077273144397625119666987645011077538995621212854358140810220111256714786182007095712935999175001246366105882211913642524427412832635299299328 : Int) = (243714702239579120905651494103987750238231668114944165951103027255794842839494017587735074654203020495565689965676366859125754647434806183791458487 : Int) * 325663258399194530401805900692142839994846919390948336642353246775391457194642279181062922485076769915511476249252270094803593310301913401691921144218355529 * (808281318856476267118592 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G013082P08LogY) * q11EdgeS000G013082P08LogP6) / ((1 : Rat) - (q11EdgeS000G013082P08LogY ^ 2))) = N3.frac (243714702239579120905651494103987750238231668114944165951103027255794842839494017587735074654203020495565689965676366859125754647434806183791458487) (312816719297294077273144397625119666987645011077538995621212854358140810220111256714786182007095712935999175001246366105882211913642524427412832635299299328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (312816719297294077273144397625119666987645011077538995621212854358140810220111256714786182007095712935999175001246366105882211913642524427412832635299299328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (156408359648647038636572198812559833493822505538769497810606427179070405110055628357393091003547856467999587500623183052941105956821262213706416317649649664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (243714702239579120905651494103987750238231668114944165951103027255794842839494017587735074654203020495565689965676366859125754647434806183791458487 : Int) * (156408359648647038636572198812559833493822505538769497810606427179070405110055628357393091003547856467999587500623183052941105956821262213706416317649649664 : Int) = (243714702239579120905651494103987750238231668114944165951103027255794842839494017587735074654203020495565689965676366859125754647434806183791458487 : Int) * 1 * 312816719297294077273144397625119666987645011077538995621212854358140810220111256714786182007095712935999175001246366105882211913642524427412832635299299328 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G013082P08LogY) * q11EdgeS000G013082P08LogP6) / ((1 : Rat) - (q11EdgeS000G013082P08LogY ^ 2)))) = N3.frac (243714702239579120905651494103987750238231668114944165951103027255794842839494017587735074654203020495565689965676366859125754647434806183791458487) (156408359648647038636572198812559833493822505538769497810606427179070405110055628357393091003547856467999587500623183052941105956821262213706416317649649664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G013082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G013082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G013082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G013082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((735127577043 : Int) * 549755813888 - (367563788521 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G013082P08LogUp - q11EdgeS000G013082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (735127577042 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (367563788521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (735127577042 : Int) = (1 : Int) * 1099511627776 * (367563788521 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G013082P08LogUp - q11EdgeS000G013082P08LogDown) / q11EdgeS000G013082P08LogDown) = N3.frac (1) (735127577042) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (215008144097826488075487537924599327144091524478356695049685765321177221649604752181404896957827259164747256268687928008436844470005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (156408359648647038636572198812559833493822505538769497810606427179070405110055628357393091003547856467999587500623183052941105956821262213706416317649649664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (782041798243235193182860994062799167469112527693847489053032135895352025550278141786965455017739282339997937503115915264705529784106311068532081588248248320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-86557403928717855240407152965571303723875917705416465293346033804862885274102759052425074251258901914611740635155641127354479739656 : Int) * 156408359648647038636572198812559833493822505538769497810606427179070405110055628357393091003547856467999587500623183052941105956821262213706416317649649664 - (243714702239579120905651494103987750238231668114944165951103027255794842839494017587735074654203020495565689965676366859125754647434806183791458487 : Int) * 215008144097826488075487537924599327144091524478356695049685765321177221649604752181404896957827259164747256268687928008436844470005) * (782041798243235193182860994062799167469112527693847489053032135895352025550278141786965455017739282339997937503115915264705529784106311068532081588248248320 : Int) = (-314832297937909148512768239375327251699289904623515989637055146690770902923139460995253613064140167886078632238468368495796481712596055532663194343425072019 : Int) * 215008144097826488075487537924599327144091524478356695049685765321177221649604752181404896957827259164747256268687928008436844470005 * 156408359648647038636572198812559833493822505538769497810606427179070405110055628357393091003547856467999587500623183052941105956821262213706416317649649664 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G013082P08LogY * q11EdgeS000G013082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G013082P08LogY) * q11EdgeS000G013082P08LogP6) / ((1 : Rat) - (q11EdgeS000G013082P08LogY ^ 2))))) = N3.frac (-314832297937909148512768239375327251699289904623515989637055146690770902923139460995253613064140167886078632238468368495796481712596055532663194343425072019) (782041798243235193182860994062799167469112527693847489053032135895352025550278141786965455017739282339997937503115915264705529784106311068532081588248248320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G013082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (782041798243235193182860994062799167469112527693847489053032135895352025550278141786965455017739282339997937503115915264705529784106311068532081588248248320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (74581317734073180502210711866645733591948750275978802590659345235381319575336279085823579313062599405288499594031898046942284563456183535435875090432000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-314832297937909148512768239375327251699289904623515989637055146690770902923139460995253613064140167886078632238468368495796481712596055532663194343425072019 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 782041798243235193182860994062799167469112527693847489053032135895352025550278141786965455017739282339997937503115915264705529784106311068532081588248248320) * (74581317734073180502210711866645733591948750275978802590659345235381319575336279085823579313062599405288499594031898046942284563456183535435875090432000000000000000000000 : Int) = (21671082457963840142538309122579536678320642548348285280233131643245480380086046550646766341413196053553863241323312596643178878991692937759868842038228107535409145026269 : Int) * 782041798243235193182860994062799167469112527693847489053032135895352025550278141786965455017739282339997937503115915264705529784106311068532081588248248320 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G013082P08LogY * q11EdgeS000G013082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G013082P08LogY) * q11EdgeS000G013082P08LogP6) / ((1 : Rat) - (q11EdgeS000G013082P08LogY ^ 2))))) + ((q11EdgeS000G013082P08LogK : Rat) * L2.lo)) = N3.frac (21671082457963840142538309122579536678320642548348285280233131643245480380086046550646766341413196053553863241323312596643178878991692937759868842038228107535409145026269) (74581317734073180502210711866645733591948750275978802590659345235381319575336279085823579313062599405288499594031898046942284563456183535435875090432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (215008144097826488075487537924599327144091524478356695049685765321177221649604752181404896957827259164747256268687928008436844470005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (156408359648647038636572198812559833493822505538769497810606427179070405110055628357393091003547856467999587500623183052941105956821262213706416317649649664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (782041798243235193182860994062799167469112527693847489053032135895352025550278141786965455017739282339997937503115915264705529784106311068532081588248248320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-86557403928717855240407152965571303723875917705416465293346033804862885274102759052425074251258901914611740635155641127354479739656 : Int) * 156408359648647038636572198812559833493822505538769497810606427179070405110055628357393091003547856467999587500623183052941105956821262213706416317649649664 + (243714702239579120905651494103987750238231668114944165951103027255794842839494017587735074654203020495565689965676366859125754647434806183791458487 : Int) * 215008144097826488075487537924599327144091524478356695049685765321177221649604752181404896957827259164747256268687928008436844470005) * (782041798243235193182860994062799167469112527693847489053032135895352025550278141786965455017739282339997937503115915264705529784106311068532081588248248320 : Int) = (-314832295500762126116977030318812310659412402241199308487613487179740630365191032600313437186789421344048427282811468839032813121338509058315132505510487149 : Int) * 215008144097826488075487537924599327144091524478356695049685765321177221649604752181404896957827259164747256268687928008436844470005 * 156408359648647038636572198812559833493822505538769497810606427179070405110055628357393091003547856467999587500623183052941105956821262213706416317649649664 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G013082P08LogY * q11EdgeS000G013082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G013082P08LogY) * q11EdgeS000G013082P08LogP6) / ((1 : Rat) - (q11EdgeS000G013082P08LogY ^ 2))))) = N3.frac (-314832295500762126116977030318812310659412402241199308487613487179740630365191032600313437186789421344048427282811468839032813121338509058315132505510487149) (782041798243235193182860994062799167469112527693847489053032135895352025550278141786965455017739282339997937503115915264705529784106311068532081588248248320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (782041798243235193182860994062799167469112527693847489053032135895352025550278141786965455017739282339997937503115915264705529784106311068532081588248248320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (735127577042 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (782041798243235193182860994062799167469112527693847489053032135895352025550278141786965455017739282339997937503115915264705529784106311068532081588248248320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-314832295500762126116977030318812310659412402241199308487613487179740630365191032600313437186789421344048427282811468839032813121338509058315132505510487149 : Int) * 735127577042 + (1 : Int) * 782041798243235193182860994062799167469112527693847489053032135895352025550278141786965455017739282339997937503115915264705529784106311068532081588248248320) * (782041798243235193182860994062799167469112527693847489053032135895352025550278141786965455017739282339997937503115915264705529784106311068532081588248248320 : Int) = (-314832295499698308321717589458818611255665147915965733627403832243990305998575905057421051876388414211131555382143417424502546144489082123054845868504622189 : Int) * 782041798243235193182860994062799167469112527693847489053032135895352025550278141786965455017739282339997937503115915264705529784106311068532081588248248320 * 735127577042 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G013082P08LogY * q11EdgeS000G013082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G013082P08LogY) * q11EdgeS000G013082P08LogP6) / ((1 : Rat) - (q11EdgeS000G013082P08LogY ^ 2))))) + ((q11EdgeS000G013082P08LogUp - q11EdgeS000G013082P08LogDown) / q11EdgeS000G013082P08LogDown)) = N3.frac (-314832295499698308321717589458818611255665147915965733627403832243990305998575905057421051876388414211131555382143417424502546144489082123054845868504622189) (782041798243235193182860994062799167469112527693847489053032135895352025550278141786965455017739282339997937503115915264705529784106311068532081588248248320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G013082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (782041798243235193182860994062799167469112527693847489053032135895352025550278141786965455017739282339997937503115915264705529784106311068532081588248248320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (74581317734073180502210711866645733591948750275978802590659345235381319575336279085823579313062599405288499594031898046942284563456183535435875090432000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-314832295499698308321717589458818611255665147915965733627403832243990305998575905057421051876388414211131555382143417424502546144489082123054845868504622189 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 782041798243235193182860994062799167469112527693847489053032135895352025550278141786965455017739282339997937503115915264705529784106311068532081588248248320) * (74581317734073180502210711866645733591948750275978802590659345235381319575336279085823579313062599405288499594031898046942284563456183535435875090432000000000000000000000 : Int) = (21671082690489745769963759611123225989997394419611126998632220214266984249487652926696562752288710257267665799396612992001639639643289896384999877337963762468244922460451 : Int) * 782041798243235193182860994062799167469112527693847489053032135895352025550278141786965455017739282339997937503115915264705529784106311068532081588248248320 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G013082P08LogY * q11EdgeS000G013082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G013082P08LogY) * q11EdgeS000G013082P08LogP6) / ((1 : Rat) - (q11EdgeS000G013082P08LogY ^ 2))))) + ((q11EdgeS000G013082P08LogUp - q11EdgeS000G013082P08LogDown) / q11EdgeS000G013082P08LogDown)) + ((q11EdgeS000G013082P08LogK : Rat) * L2.hi)) = N3.frac (21671082690489745769963759611123225989997394419611126998632220214266984249487652926696562752288710257267665799396612992001639639643289896384999877337963762468244922460451) (74581317734073180502210711866645733591948750275978802590659345235381319575336279085823579313062599405288499594031898046942284563456183535435875090432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (74581317734073180502210711866645733591948750275978802590659345235381319575336279085823579313062599405288499594031898046942284563456183535435875090432000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (319484930984 : Int) * 74581317734073180502210711866645733591948750275978802590659345235381319575336279085823579313062599405288499594031898046942284563456183535435875090432000000000000000000000 ≤ (21671082457963840142538309122579536678320642548348285280233131643245480380086046550646766341413196053553863241323312596643178878991692937759868842038228107535409145026269 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57595631715984383665274681006428878410529229923789574250501728814320905520427236004296652379391704752493975609746746700211866251549173893404125389965680605989482470047744 rfl
  have hInt115 : (21671082457963840142538309122579536678320642548348285280233131643245480380086046550646766341413196053553863241323312596643178878991692937759868842038228107535409145026269 : Int) * 1099511627776 < ((319484930984 : Int)+1) * 74581317734073180502210711866645733591948750275978802590659345235381319575336279085823579313062599405288499594031898046942284563456183535435875090432000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16985686018088796836936030860216855181419520352189228340157616421060414054909043081526926933670894652794523984285151346730418311907009642031749700466319394010517529952255 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G013082P08LogY * q11EdgeS000G013082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G013082P08LogY) * q11EdgeS000G013082P08LogP6) / ((1 : Rat) - (q11EdgeS000G013082P08LogY ^ 2))))) + ((q11EdgeS000G013082P08LogK : Rat) * L2.lo))) = N3.frac (319484930984) 1099511627776 := root129_rdn_cert (319484930984 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (74581317734073180502210711866645733591948750275978802590659345235381319575336279085823579313062599405288499594031898046942284563456183535435875090432000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((319484934413 : Int)-1) * 74581317734073180502210711866645733591948750275978802590659345235381319575336279085823579313062599405288499594031898046942284563456183535435875090432000000000000000000000 < (21671082690489745769963759611123225989997394419611126998632220214266984249487652926696562752288710257267665799396612992001639639643289896384999877337963762468244922460451 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57775435812237276835720676918972579118874378408877176988917764472400146867394562356205898627172458489364655293605787739920885115560762022932781406777390204337381993086975 rfl
  have hInt119 : (21671082690489745769963759611123225989997394419611126998632220214266984249487652926696562752288710257267665799396612992001639639643289896384999877337963762468244922460451 : Int) * 1099511627776 ≤ (319484934413 : Int) * 74581317734073180502210711866645733591948750275978802590659345235381319575336279085823579313062599405288499594031898046942284563456183535435875090432000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16805881921835903666490034947673154473074371867101625601741580762981172707941716729617680685890140915923844300426110307021399447895421512503093683654609795662618006913024 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G013082P08LogY * q11EdgeS000G013082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G013082P08LogY) * q11EdgeS000G013082P08LogP6) / ((1 : Rat) - (q11EdgeS000G013082P08LogY ^ 2))))) + ((q11EdgeS000G013082P08LogUp - q11EdgeS000G013082P08LogDown) / q11EdgeS000G013082P08LogDown)) + ((q11EdgeS000G013082P08LogK : Rat) * L2.hi))) = N3.frac (319484934413) 1099511627776 := root129_rup_cert (319484934413 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G013082P08LogPositive.lo = N3.frac (39935616373) (137438953472) := rfl
  have hBridge122 : q11EdgeS000G013082P08LogPositive.hi = N3.frac (319484934413) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (319484930984 : Int) * 137438953472 = (39935616373 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G013082P08LogY * q11EdgeS000G013082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G013082P08LogY) * q11EdgeS000G013082P08LogP6) / ((1 : Rat) - (q11EdgeS000G013082P08LogY ^ 2))))) + ((q11EdgeS000G013082P08LogK : Rat) * L2.lo))) = q11EdgeS000G013082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (319484934413 : Int) * 1099511627776 = (319484934413 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G013082P08LogY * q11EdgeS000G013082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G013082P08LogY) * q11EdgeS000G013082P08LogP6) / ((1 : Rat) - (q11EdgeS000G013082P08LogY ^ 2))))) + ((q11EdgeS000G013082P08LogUp - q11EdgeS000G013082P08LogDown) / q11EdgeS000G013082P08LogDown)) + ((q11EdgeS000G013082P08LogK : Rat) * L2.hi))) = q11EdgeS000G013082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G013082P08LogValue : QI := ⟨((39935616373 : Rat) / 137438953472), ((319484934413 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G013082P08LogValue_exact : logI q11EdgeS000G013082P08LogArgument = q11EdgeS000G013082P08LogValue := by
  refine q11LogI082_exact q11EdgeS000G013082P08LogArgument q11EdgeS000G013082P08LogK q11EdgeS000G013082P08LogPositive q11EdgeS000G013082P08LogValue q11EdgeS000G013082P08LogK_exact q11EdgeS000G013082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082P08LogArgument = N3.frac (208980630757442665408538060416463020561) (156283508246437647231616054164025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (156283508246437647231616054164025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156283508246437647231616054164024999999 rfl
  have hInt7 : (0 : Int) * 156283508246437647231616054164025000000 < (208980630757442665408538060416463020561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 208980630757442665408538060416463020560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G013082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G013082P08LogPositive.lo = N3.frac (39935616373) (137438953472) := rfl
  have hBridge10 : q11EdgeS000G013082P08LogPositive.hi = N3.frac (319484934413) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G013082P08LogValue.lo = N3.frac (39935616373) (137438953472) := rfl
  have hBridge12 : q11EdgeS000G013082P08LogValue.hi = N3.frac (319484934413) (1099511627776) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (39935616373 : Int) * 137438953472 = (39935616373 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS000G013082P08LogPositive.lo = q11EdgeS000G013082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (319484934413 : Int) * 1099511627776 = (319484934413 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G013082P08LogPositive.hi = q11EdgeS000G013082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G013082P08AtanMagnitude : Rat := ((14453123370740215831 : Rat) / 296404432500000000)
def q11EdgeS000G013082P08AtanReduced : Rat := ((296404432500000000 : Rat) / 14453123370740215831)
def q11EdgeS000G013082P08AtanRatio : Rat := ((296404432500000000 : Rat) / 14453123370740215831)
def q11EdgeS000G013082P08AtanDown : Rat := ((22548767605 : Rat) / 1099511627776)
def q11EdgeS000G013082P08AtanUp : Rat := ((11274383803 : Rat) / 549755813888)
def q11EdgeS000G013082P08AtanIndex : Nat := 0
theorem q11EdgeS000G013082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G013082P08AtanArgument = q11EdgeS000G013082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS000G013082P08AtanArgument = N3.frac (14453123370740215831) (296404432500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (296404432500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 296404432499999999 rfl
  have hInt5 : (0 : Int) * 296404432500000000 ≤ (14453123370740215831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14453123370740215831 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G013082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G013082P08AtanMagnitude = N3.frac (14453123370740215831) (296404432500000000) := rfl
  have hInt8 : (296404432500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (296404432500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14453123370740215831 : Int) * 296404432500000000 = (14453123370740215831 : Int) * 296404432500000000 := rfl
  have hBridge11 : q11EdgeS000G013082P08AtanArgument = q11EdgeS000G013082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G013082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS000G013082P08AtanMagnitude = q11EdgeS000G013082P08AtanReduced := by
  have hBridge1 : q11EdgeS000G013082P08AtanMagnitude = N3.frac (14453123370740215831) (296404432500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (296404432500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 296404432499999999 rfl
  have hInt5 : (1 : Int) * 296404432500000000 < (14453123370740215831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14156718938240215830 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G013082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (296404432500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14453123370740215831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14453123370740215831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 296404432500000000 * (14453123370740215831 : Int) = (296404432500000000 : Int) * 1 * (14453123370740215831 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G013082P08AtanMagnitude) = N3.frac (296404432500000000) (14453123370740215831) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G013082P08AtanReduced = N3.frac (296404432500000000) (14453123370740215831) := rfl
  have hInt14 : (14453123370740215831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (14453123370740215831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (296404432500000000 : Int) * 14453123370740215831 = (296404432500000000 : Int) * 14453123370740215831 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G013082P08AtanMagnitude) = q11EdgeS000G013082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G013082P08AtanIndex_exact : atIdx q11EdgeS000G013082P08AtanReduced = q11EdgeS000G013082P08AtanIndex := by
  have hBridge1 : q11EdgeS000G013082P08AtanReduced = N3.frac (296404432500000000) (14453123370740215831) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (14453123370740215831 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14453123370740215830 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (296404432500000000 : Int) * 8 < (1 : Int) * 14453123370740215831 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12081887910740215830 rfl
  have hBridge13 : q11EdgeS000G013082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G013082P08AtanIndex]
theorem q11EdgeS000G013082P08AtanRatio_exact : (q11EdgeS000G013082P08AtanReduced - (q11EdgeS000G013082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS000G013082P08AtanReduced * ((q11EdgeS000G013082P08AtanIndex : Rat) / 4)) = q11EdgeS000G013082P08AtanRatio := by
  have hBridge1 : q11EdgeS000G013082P08AtanReduced = N3.frac (296404432500000000) (14453123370740215831) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G013082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G013082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G013082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G013082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (14453123370740215831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14453123370740215831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((296404432500000000 : Int) * 1 - (0 : Int) * 14453123370740215831) * (14453123370740215831 : Int) = (296404432500000000 : Int) * 14453123370740215831 * 1 := rfl
  have hBridge16 : (q11EdgeS000G013082P08AtanReduced - ((q11EdgeS000G013082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (296404432500000000) (14453123370740215831) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (14453123370740215831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (296404432500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 14453123370740215831 * 1 := rfl
  have hBridge22 : (q11EdgeS000G013082P08AtanReduced * ((q11EdgeS000G013082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G013082P08AtanReduced * ((q11EdgeS000G013082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (14453123370740215831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14453123370740215831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (296404432500000000 : Int) * 1 * (14453123370740215831 : Int) = (296404432500000000 : Int) * 14453123370740215831 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G013082P08AtanReduced - ((q11EdgeS000G013082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G013082P08AtanReduced * ((q11EdgeS000G013082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (296404432500000000) (14453123370740215831) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G013082P08AtanRatio = N3.frac (296404432500000000) (14453123370740215831) := rfl
  have hInt35 : (14453123370740215831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (14453123370740215831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (296404432500000000 : Int) * 14453123370740215831 = (296404432500000000 : Int) * 14453123370740215831 := rfl
  have hBridge38 : ((q11EdgeS000G013082P08AtanReduced - ((q11EdgeS000G013082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G013082P08AtanReduced * ((q11EdgeS000G013082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G013082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G013082P08AtanDown_exact : rdn q11EdgeS000G013082P08AtanRatio = q11EdgeS000G013082P08AtanDown := by
  have hBridge1 : q11EdgeS000G013082P08AtanRatio = N3.frac (296404432500000000) (14453123370740215831) := rfl
  have hInt2 : 0 < (14453123370740215831 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (22548767605 : Int) * 14453123370740215831 ≤ (296404432500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4881133519239045245 rfl
  have hInt4 : (296404432500000000 : Int) * 1099511627776 < ((22548767605 : Int)+1) * 14453123370740215831 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9571989851501170585 rfl
  have hBridge5 : (rdn q11EdgeS000G013082P08AtanRatio) = N3.frac (22548767605) 1099511627776 := root129_rdn_cert (22548767605 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G013082P08AtanDown = N3.frac (22548767605) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22548767605 : Int) * 1099511627776 = (22548767605 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G013082P08AtanRatio) = q11EdgeS000G013082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G013082P08AtanUp_exact : rup q11EdgeS000G013082P08AtanRatio = q11EdgeS000G013082P08AtanUp := by
  have hBridge1 : q11EdgeS000G013082P08AtanRatio = N3.frac (296404432500000000) (14453123370740215831) := rfl
  have hInt2 : 0 < (14453123370740215831 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((22548767606 : Int)-1) * 14453123370740215831 < (296404432500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4881133519239045244 rfl
  have hInt4 : (296404432500000000 : Int) * 1099511627776 ≤ (22548767606 : Int) * 14453123370740215831 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9571989851501170586 rfl
  have hBridge5 : (rup q11EdgeS000G013082P08AtanRatio) = N3.frac (22548767606) 1099511627776 := root129_rup_cert (22548767606 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G013082P08AtanUp = N3.frac (11274383803) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22548767606 : Int) * 549755813888 = (11274383803 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G013082P08AtanRatio) = q11EdgeS000G013082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G013082P08AtanH0 : Rat := ((255606907782768970394031144862151638858713850007283930609051623207321860326384295862197695322673262845005625444614707458399 : Rat) / (99 * 2 ^ 400))
def q11EdgeS000G013082P08AtanH1 : Rat := ((70469790237773979181001181681061367453595816652146123098375344687110186672380930405977918352900713 : Rat) / (99 * 2 ^ 320))
def q11EdgeS000G013082P08AtanH2 : Rat := ((174865329092923904547290302467819656713221402077759301991980266973929290699 : Rat) / (495 * 2 ^ 240))
def q11EdgeS000G013082P08AtanH3 : Rat := ((144641348437432668248662443052289505485298299133199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G013082P08AtanH4 : Rat := ((13293607993476382244843711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G013082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G013082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G013082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G013082P08AtanP1 : Rat := ((508446920504297436025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G013082P08AtanP2 : Rat := ((258518270970303356475932489981388967800625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G013082P08AtanP3 : Rat := ((131442818768946254281790100246232412318815411755076470892515625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G013082P08AtanP4 : Rat := ((66831696425475191124191331482022537049074480854029663003108930132026173049750390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G013082P08AtanP5 : Rat := ((33980370239610923616074716358909920151102637455944182036513797291886536115894256689260201758429697265625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G013082P08AtanP6 : Rat := ((17277214605926049697964455695729964392901467014489995694032547667093821181430166557807782561069288512089745886271640869140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G013082P08AtanH6_exact : hsum (-q11EdgeS000G013082P08AtanDown ^ 2) 6 0 = q11EdgeS000G013082P08AtanH6 := by
  have hBridge1 : q11EdgeS000G013082P08AtanDown = N3.frac (22548767605) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22548767605 : Int) * (22548767605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (508446920504297436025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G013082P08AtanDown * q11EdgeS000G013082P08AtanDown) = N3.frac (508446920504297436025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P08AtanDown ^ 2) = (q11EdgeS000G013082P08AtanDown * q11EdgeS000G013082P08AtanDown) := pow_two q11EdgeS000G013082P08AtanDown
  have hBridge8 : (q11EdgeS000G013082P08AtanDown ^ 2) = N3.frac (508446920504297436025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082P08AtanDown ^ 2)) = N3.frac (-508446920504297436025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (508446920504297436025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G013082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G013082P08AtanH5_exact : hsum (-q11EdgeS000G013082P08AtanDown ^ 2) 5 1 = q11EdgeS000G013082P08AtanH5 := by
  have hBridge1 : q11EdgeS000G013082P08AtanDown = N3.frac (22548767605) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22548767605 : Int) * (22548767605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (508446920504297436025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G013082P08AtanDown * q11EdgeS000G013082P08AtanDown) = N3.frac (508446920504297436025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P08AtanDown ^ 2) = (q11EdgeS000G013082P08AtanDown * q11EdgeS000G013082P08AtanDown) := pow_two q11EdgeS000G013082P08AtanDown
  have hBridge8 : (q11EdgeS000G013082P08AtanDown ^ 2) = N3.frac (508446920504297436025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082P08AtanDown ^ 2)) = N3.frac (-508446920504297436025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (508446920504297436025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-508446920504297436025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G013082P08AtanDown ^ 2)) * q11EdgeS000G013082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G013082P08AtanDown ^ 2)) * q11EdgeS000G013082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G013082P08AtanDown ^ 2)) * q11EdgeS000G013082P08AtanH6)) = q11EdgeS000G013082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082P08AtanDown ^ 2) 5 0 q11EdgeS000G013082P08AtanH6 q11EdgeS000G013082P08AtanH5 q11EdgeS000G013082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_16f49191f2a528b9 : q11EdgeS000G013082P08AtanH4 = N3.frac (13293607993476382244843711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G013082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P08AtanH4_exact : hsum (-q11EdgeS000G013082P08AtanDown ^ 2) 4 2 = q11EdgeS000G013082P08AtanH4 := by
  have hBridge1 : q11EdgeS000G013082P08AtanDown = N3.frac (22548767605) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22548767605 : Int) * (22548767605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (508446920504297436025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G013082P08AtanDown * q11EdgeS000G013082P08AtanDown) = N3.frac (508446920504297436025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P08AtanDown ^ 2) = (q11EdgeS000G013082P08AtanDown * q11EdgeS000G013082P08AtanDown) := pow_two q11EdgeS000G013082P08AtanDown
  have hBridge8 : (q11EdgeS000G013082P08AtanDown ^ 2) = N3.frac (508446920504297436025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082P08AtanDown ^ 2)) = N3.frac (-508446920504297436025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (508446920504297436025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082P08AtanH4 = N3.frac (13293607993476382244843711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_16f49191f2a528b9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-508446920504297436025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-508446920504297436025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G013082P08AtanDown ^ 2)) * q11EdgeS000G013082P08AtanH5) = N3.frac (-508446920504297436025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-508446920504297436025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13293607993476382244843711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G013082P08AtanDown ^ 2)) * q11EdgeS000G013082P08AtanH5)) = N3.frac (13293607993476382244843711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13293607993476382244843711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13293607993476382244843711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G013082P08AtanDown ^ 2)) * q11EdgeS000G013082P08AtanH5)) = q11EdgeS000G013082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082P08AtanDown ^ 2) 4 1 q11EdgeS000G013082P08AtanH5 q11EdgeS000G013082P08AtanH4 q11EdgeS000G013082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e08191bf8b2bf3b1 : q11EdgeS000G013082P08AtanH3 = N3.frac (144641348437432668248662443052289505485298299133199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G013082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P08AtanH3_exact : hsum (-q11EdgeS000G013082P08AtanDown ^ 2) 3 3 = q11EdgeS000G013082P08AtanH3 := by
  have hBridge1 : q11EdgeS000G013082P08AtanDown = N3.frac (22548767605) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22548767605 : Int) * (22548767605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (508446920504297436025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G013082P08AtanDown * q11EdgeS000G013082P08AtanDown) = N3.frac (508446920504297436025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P08AtanDown ^ 2) = (q11EdgeS000G013082P08AtanDown * q11EdgeS000G013082P08AtanDown) := pow_two q11EdgeS000G013082P08AtanDown
  have hBridge8 : (q11EdgeS000G013082P08AtanDown ^ 2) = N3.frac (508446920504297436025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082P08AtanDown ^ 2)) = N3.frac (-508446920504297436025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (508446920504297436025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082P08AtanH3 = N3.frac (144641348437432668248662443052289505485298299133199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e08191bf8b2bf3b1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082P08AtanH4 = N3.frac (13293607993476382244843711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_16f49191f2a528b9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-508446920504297436025 : Int) * (13293607993476382244843711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-6759094046674379071765055231787637234146088775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G013082P08AtanDown ^ 2)) * q11EdgeS000G013082P08AtanH4) = N3.frac (-6759094046674379071765055231787637234146088775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-6759094046674379071765055231787637234146088775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144641348437432668248662443052289505485298299133199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G013082P08AtanDown ^ 2)) * q11EdgeS000G013082P08AtanH4)) = N3.frac (144641348437432668248662443052289505485298299133199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144641348437432668248662443052289505485298299133199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144641348437432668248662443052289505485298299133199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G013082P08AtanDown ^ 2)) * q11EdgeS000G013082P08AtanH4)) = q11EdgeS000G013082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082P08AtanDown ^ 2) 3 2 q11EdgeS000G013082P08AtanH4 q11EdgeS000G013082P08AtanH3 q11EdgeS000G013082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d5b7f837ddcc1ebf : q11EdgeS000G013082P08AtanH2 = N3.frac (174865329092923904547290302467819656713221402077759301991980266973929290699) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G013082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P08AtanH2_exact : hsum (-q11EdgeS000G013082P08AtanDown ^ 2) 2 4 = q11EdgeS000G013082P08AtanH2 := by
  have hBridge1 : q11EdgeS000G013082P08AtanDown = N3.frac (22548767605) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22548767605 : Int) * (22548767605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (508446920504297436025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G013082P08AtanDown * q11EdgeS000G013082P08AtanDown) = N3.frac (508446920504297436025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P08AtanDown ^ 2) = (q11EdgeS000G013082P08AtanDown * q11EdgeS000G013082P08AtanDown) := pow_two q11EdgeS000G013082P08AtanDown
  have hBridge8 : (q11EdgeS000G013082P08AtanDown ^ 2) = N3.frac (508446920504297436025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082P08AtanDown ^ 2)) = N3.frac (-508446920504297436025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (508446920504297436025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082P08AtanH2 = N3.frac (174865329092923904547290302467819656713221402077759301991980266973929290699) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d5b7f837ddcc1ebf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082P08AtanH3 = N3.frac (144641348437432668248662443052289505485298299133199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e08191bf8b2bf3b1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-508446920504297436025 : Int) * (144641348437432668248662443052289505485298299133199 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-10506064027228816291230021145855270739900742585394972411749390808013425 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G013082P08AtanDown ^ 2)) * q11EdgeS000G013082P08AtanH3) = N3.frac (-10506064027228816291230021145855270739900742585394972411749390808013425) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-10506064027228816291230021145855270739900742585394972411749390808013425 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174865329092923904547290302467819656713221402077759301991980266973929290699 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G013082P08AtanDown ^ 2)) * q11EdgeS000G013082P08AtanH3)) = N3.frac (174865329092923904547290302467819656713221402077759301991980266973929290699) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174865329092923904547290302467819656713221402077759301991980266973929290699 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174865329092923904547290302467819656713221402077759301991980266973929290699 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G013082P08AtanDown ^ 2)) * q11EdgeS000G013082P08AtanH3)) = q11EdgeS000G013082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082P08AtanDown ^ 2) 2 3 q11EdgeS000G013082P08AtanH3 q11EdgeS000G013082P08AtanH2 q11EdgeS000G013082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4c7f0cb7ebb35376 : q11EdgeS000G013082P08AtanH1 = N3.frac (70469790237773979181001181681061367453595816652146123098375344687110186672380930405977918352900713) (((99 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G013082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P08AtanH1_exact : hsum (-q11EdgeS000G013082P08AtanDown ^ 2) 1 5 = q11EdgeS000G013082P08AtanH1 := by
  have hBridge1 : q11EdgeS000G013082P08AtanDown = N3.frac (22548767605) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22548767605 : Int) * (22548767605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (508446920504297436025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G013082P08AtanDown * q11EdgeS000G013082P08AtanDown) = N3.frac (508446920504297436025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P08AtanDown ^ 2) = (q11EdgeS000G013082P08AtanDown * q11EdgeS000G013082P08AtanDown) := pow_two q11EdgeS000G013082P08AtanDown
  have hBridge8 : (q11EdgeS000G013082P08AtanDown ^ 2) = N3.frac (508446920504297436025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082P08AtanDown ^ 2)) = N3.frac (-508446920504297436025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (508446920504297436025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082P08AtanH1 = N3.frac (70469790237773979181001181681061367453595816652146123098375344687110186672380930405977918352900713) (((99 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4c7f0cb7ebb35376
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082P08AtanH2 = N3.frac (174865329092923904547290302467819656713221402077759301991980266973929290699) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d5b7f837ddcc1ebf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-508446920504297436025 : Int) * (174865329092923904547290302467819656713221402077759301991980266973929290699 : Int) * (((99 * 2 ^ 320 : Nat) : Int) : Int) = (-17781947616053538034534622533852328293432585623418309877028371023064278380207744779830516006295 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G013082P08AtanDown ^ 2)) * q11EdgeS000G013082P08AtanH2) = N3.frac (-17781947616053538034534622533852328293432585623418309877028371023064278380207744779830516006295) (((99 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 320 : Nat) : Int) + (-17781947616053538034534622533852328293432585623418309877028371023064278380207744779830516006295 : Int) * 3) * (((99 * 2 ^ 320 : Nat) : Int) : Int) = (70469790237773979181001181681061367453595816652146123098375344687110186672380930405977918352900713 : Int) * 3 * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G013082P08AtanDown ^ 2)) * q11EdgeS000G013082P08AtanH2)) = N3.frac (70469790237773979181001181681061367453595816652146123098375344687110186672380930405977918352900713) (((99 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (70469790237773979181001181681061367453595816652146123098375344687110186672380930405977918352900713 : Int) * ((99 * 2 ^ 320 : Nat) : Int) = (70469790237773979181001181681061367453595816652146123098375344687110186672380930405977918352900713 : Int) * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G013082P08AtanDown ^ 2)) * q11EdgeS000G013082P08AtanH2)) = q11EdgeS000G013082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082P08AtanDown ^ 2) 1 4 q11EdgeS000G013082P08AtanH2 q11EdgeS000G013082P08AtanH1 q11EdgeS000G013082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d3ee2c53c0457f50 : q11EdgeS000G013082P08AtanH0 = N3.frac (255606907782768970394031144862151638858713850007283930609051623207321860326384295862197695322673262845005625444614707458399) (((99 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G013082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P08AtanH0_exact : hsum (-q11EdgeS000G013082P08AtanDown ^ 2) 0 6 = q11EdgeS000G013082P08AtanH0 := by
  have hBridge1 : q11EdgeS000G013082P08AtanDown = N3.frac (22548767605) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22548767605 : Int) * (22548767605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (508446920504297436025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G013082P08AtanDown * q11EdgeS000G013082P08AtanDown) = N3.frac (508446920504297436025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P08AtanDown ^ 2) = (q11EdgeS000G013082P08AtanDown * q11EdgeS000G013082P08AtanDown) := pow_two q11EdgeS000G013082P08AtanDown
  have hBridge8 : (q11EdgeS000G013082P08AtanDown ^ 2) = N3.frac (508446920504297436025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082P08AtanDown ^ 2)) = N3.frac (-508446920504297436025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (508446920504297436025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082P08AtanH0 = N3.frac (255606907782768970394031144862151638858713850007283930609051623207321860326384295862197695322673262845005625444614707458399) (((99 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d3ee2c53c0457f50
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082P08AtanH1 = N3.frac (70469790237773979181001181681061367453595816652146123098375344687110186672380930405977918352900713) (((99 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4c7f0cb7ebb35376
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-508446920504297436025 : Int) * (70469790237773979181001181681061367453595816652146123098375344687110186672380930405977918352900713 : Int) * (((99 * 2 ^ 400 : Nat) : Int) : Int) = (-35830147834979981904853166146536699927023482809197161183653090202254253282982406137194652060382467148788580687294385825 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G013082P08AtanDown ^ 2)) * q11EdgeS000G013082P08AtanH1) = N3.frac (-35830147834979981904853166146536699927023482809197161183653090202254253282982406137194652060382467148788580687294385825) (((99 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 400 : Nat) : Int) + (-35830147834979981904853166146536699927023482809197161183653090202254253282982406137194652060382467148788580687294385825 : Int) * 1) * (((99 * 2 ^ 400 : Nat) : Int) : Int) = (255606907782768970394031144862151638858713850007283930609051623207321860326384295862197695322673262845005625444614707458399 : Int) * 1 * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G013082P08AtanDown ^ 2)) * q11EdgeS000G013082P08AtanH1)) = N3.frac (255606907782768970394031144862151638858713850007283930609051623207321860326384295862197695322673262845005625444614707458399) (((99 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (255606907782768970394031144862151638858713850007283930609051623207321860326384295862197695322673262845005625444614707458399 : Int) * ((99 * 2 ^ 400 : Nat) : Int) = (255606907782768970394031144862151638858713850007283930609051623207321860326384295862197695322673262845005625444614707458399 : Int) * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G013082P08AtanDown ^ 2)) * q11EdgeS000G013082P08AtanH1)) = q11EdgeS000G013082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082P08AtanDown ^ 2) 0 5 q11EdgeS000G013082P08AtanH1 q11EdgeS000G013082P08AtanH0 q11EdgeS000G013082P08AtanH1_exact hBridge33
theorem q11EdgeS000G013082P08AtanP0_exact : (q11EdgeS000G013082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G013082P08AtanP0 := by
  have hBridge1 : q11EdgeS000G013082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G013082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_97a7cac27dcf426e : q11EdgeS000G013082P08AtanP1 = N3.frac (508446920504297436025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G013082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P08AtanP1_exact : (q11EdgeS000G013082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G013082P08AtanP1 := by
  have hBridge1 : q11EdgeS000G013082P08AtanP1 = N3.frac (508446920504297436025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_97a7cac27dcf426e
  have hBridge2 : q11EdgeS000G013082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G013082P08AtanDown = N3.frac (22548767605) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22548767605 : Int) * (22548767605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (508446920504297436025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G013082P08AtanDown * q11EdgeS000G013082P08AtanDown) = N3.frac (508446920504297436025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P08AtanDown ^ 2) = (q11EdgeS000G013082P08AtanDown * q11EdgeS000G013082P08AtanDown) := pow_two q11EdgeS000G013082P08AtanDown
  have hBridge10 : (q11EdgeS000G013082P08AtanDown ^ 2) = N3.frac (508446920504297436025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (508446920504297436025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (508446920504297436025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082P08AtanP0 * (q11EdgeS000G013082P08AtanDown ^ 2)) = N3.frac (508446920504297436025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (508446920504297436025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (508446920504297436025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082P08AtanP0 * (q11EdgeS000G013082P08AtanDown ^ 2)) = q11EdgeS000G013082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P08AtanDown ^ 2) 0 q11EdgeS000G013082P08AtanP0 q11EdgeS000G013082P08AtanP1 q11EdgeS000G013082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3a79453aeae2605a : q11EdgeS000G013082P08AtanP2 = N3.frac (258518270970303356475932489981388967800625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G013082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P08AtanP2_exact : (q11EdgeS000G013082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G013082P08AtanP2 := by
  have hBridge1 : q11EdgeS000G013082P08AtanP2 = N3.frac (258518270970303356475932489981388967800625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3a79453aeae2605a
  have hBridge2 : q11EdgeS000G013082P08AtanP1 = N3.frac (508446920504297436025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_97a7cac27dcf426e
  have hBridge3 : q11EdgeS000G013082P08AtanDown = N3.frac (22548767605) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22548767605 : Int) * (22548767605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (508446920504297436025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G013082P08AtanDown * q11EdgeS000G013082P08AtanDown) = N3.frac (508446920504297436025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P08AtanDown ^ 2) = (q11EdgeS000G013082P08AtanDown * q11EdgeS000G013082P08AtanDown) := pow_two q11EdgeS000G013082P08AtanDown
  have hBridge10 : (q11EdgeS000G013082P08AtanDown ^ 2) = N3.frac (508446920504297436025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (508446920504297436025 : Int) * (508446920504297436025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (258518270970303356475932489981388967800625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082P08AtanP1 * (q11EdgeS000G013082P08AtanDown ^ 2)) = N3.frac (258518270970303356475932489981388967800625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (258518270970303356475932489981388967800625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (258518270970303356475932489981388967800625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082P08AtanP1 * (q11EdgeS000G013082P08AtanDown ^ 2)) = q11EdgeS000G013082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P08AtanDown ^ 2) 1 q11EdgeS000G013082P08AtanP1 q11EdgeS000G013082P08AtanP2 q11EdgeS000G013082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5ad9e64dbb5359f1 : q11EdgeS000G013082P08AtanP3 = N3.frac (131442818768946254281790100246232412318815411755076470892515625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G013082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P08AtanP3_exact : (q11EdgeS000G013082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G013082P08AtanP3 := by
  have hBridge1 : q11EdgeS000G013082P08AtanP3 = N3.frac (131442818768946254281790100246232412318815411755076470892515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5ad9e64dbb5359f1
  have hBridge2 : q11EdgeS000G013082P08AtanP2 = N3.frac (258518270970303356475932489981388967800625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3a79453aeae2605a
  have hBridge3 : q11EdgeS000G013082P08AtanDown = N3.frac (22548767605) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22548767605 : Int) * (22548767605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (508446920504297436025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G013082P08AtanDown * q11EdgeS000G013082P08AtanDown) = N3.frac (508446920504297436025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P08AtanDown ^ 2) = (q11EdgeS000G013082P08AtanDown * q11EdgeS000G013082P08AtanDown) := pow_two q11EdgeS000G013082P08AtanDown
  have hBridge10 : (q11EdgeS000G013082P08AtanDown ^ 2) = N3.frac (508446920504297436025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (258518270970303356475932489981388967800625 : Int) * (508446920504297436025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (131442818768946254281790100246232412318815411755076470892515625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082P08AtanP2 * (q11EdgeS000G013082P08AtanDown ^ 2)) = N3.frac (131442818768946254281790100246232412318815411755076470892515625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (131442818768946254281790100246232412318815411755076470892515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (131442818768946254281790100246232412318815411755076470892515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082P08AtanP2 * (q11EdgeS000G013082P08AtanDown ^ 2)) = q11EdgeS000G013082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P08AtanDown ^ 2) 2 q11EdgeS000G013082P08AtanP2 q11EdgeS000G013082P08AtanP3 q11EdgeS000G013082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b29b17776790326a : q11EdgeS000G013082P08AtanP4 = N3.frac (66831696425475191124191331482022537049074480854029663003108930132026173049750390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G013082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P08AtanP4_exact : (q11EdgeS000G013082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G013082P08AtanP4 := by
  have hBridge1 : q11EdgeS000G013082P08AtanP4 = N3.frac (66831696425475191124191331482022537049074480854029663003108930132026173049750390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b29b17776790326a
  have hBridge2 : q11EdgeS000G013082P08AtanP3 = N3.frac (131442818768946254281790100246232412318815411755076470892515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5ad9e64dbb5359f1
  have hBridge3 : q11EdgeS000G013082P08AtanDown = N3.frac (22548767605) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22548767605 : Int) * (22548767605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (508446920504297436025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G013082P08AtanDown * q11EdgeS000G013082P08AtanDown) = N3.frac (508446920504297436025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P08AtanDown ^ 2) = (q11EdgeS000G013082P08AtanDown * q11EdgeS000G013082P08AtanDown) := pow_two q11EdgeS000G013082P08AtanDown
  have hBridge10 : (q11EdgeS000G013082P08AtanDown ^ 2) = N3.frac (508446920504297436025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (131442818768946254281790100246232412318815411755076470892515625 : Int) * (508446920504297436025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (66831696425475191124191331482022537049074480854029663003108930132026173049750390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082P08AtanP3 * (q11EdgeS000G013082P08AtanDown ^ 2)) = N3.frac (66831696425475191124191331482022537049074480854029663003108930132026173049750390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (66831696425475191124191331482022537049074480854029663003108930132026173049750390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (66831696425475191124191331482022537049074480854029663003108930132026173049750390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082P08AtanP3 * (q11EdgeS000G013082P08AtanDown ^ 2)) = q11EdgeS000G013082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P08AtanDown ^ 2) 3 q11EdgeS000G013082P08AtanP3 q11EdgeS000G013082P08AtanP4 q11EdgeS000G013082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8842b2ef100d512f : q11EdgeS000G013082P08AtanP5 = N3.frac (33980370239610923616074716358909920151102637455944182036513797291886536115894256689260201758429697265625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G013082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P08AtanP5_exact : (q11EdgeS000G013082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G013082P08AtanP5 := by
  have hBridge1 : q11EdgeS000G013082P08AtanP5 = N3.frac (33980370239610923616074716358909920151102637455944182036513797291886536115894256689260201758429697265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8842b2ef100d512f
  have hBridge2 : q11EdgeS000G013082P08AtanP4 = N3.frac (66831696425475191124191331482022537049074480854029663003108930132026173049750390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b29b17776790326a
  have hBridge3 : q11EdgeS000G013082P08AtanDown = N3.frac (22548767605) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22548767605 : Int) * (22548767605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (508446920504297436025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G013082P08AtanDown * q11EdgeS000G013082P08AtanDown) = N3.frac (508446920504297436025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P08AtanDown ^ 2) = (q11EdgeS000G013082P08AtanDown * q11EdgeS000G013082P08AtanDown) := pow_two q11EdgeS000G013082P08AtanDown
  have hBridge10 : (q11EdgeS000G013082P08AtanDown ^ 2) = N3.frac (508446920504297436025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (66831696425475191124191331482022537049074480854029663003108930132026173049750390625 : Int) * (508446920504297436025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (33980370239610923616074716358909920151102637455944182036513797291886536115894256689260201758429697265625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082P08AtanP4 * (q11EdgeS000G013082P08AtanDown ^ 2)) = N3.frac (33980370239610923616074716358909920151102637455944182036513797291886536115894256689260201758429697265625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33980370239610923616074716358909920151102637455944182036513797291886536115894256689260201758429697265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (33980370239610923616074716358909920151102637455944182036513797291886536115894256689260201758429697265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082P08AtanP4 * (q11EdgeS000G013082P08AtanDown ^ 2)) = q11EdgeS000G013082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P08AtanDown ^ 2) 4 q11EdgeS000G013082P08AtanP4 q11EdgeS000G013082P08AtanP5 q11EdgeS000G013082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b4ca848120713858 : q11EdgeS000G013082P08AtanP6 = N3.frac (17277214605926049697964455695729964392901467014489995694032547667093821181430166557807782561069288512089745886271640869140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G013082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P08AtanP6_exact : (q11EdgeS000G013082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G013082P08AtanP6 := by
  have hBridge1 : q11EdgeS000G013082P08AtanP6 = N3.frac (17277214605926049697964455695729964392901467014489995694032547667093821181430166557807782561069288512089745886271640869140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b4ca848120713858
  have hBridge2 : q11EdgeS000G013082P08AtanP5 = N3.frac (33980370239610923616074716358909920151102637455944182036513797291886536115894256689260201758429697265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8842b2ef100d512f
  have hBridge3 : q11EdgeS000G013082P08AtanDown = N3.frac (22548767605) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22548767605 : Int) * (22548767605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (508446920504297436025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G013082P08AtanDown * q11EdgeS000G013082P08AtanDown) = N3.frac (508446920504297436025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P08AtanDown ^ 2) = (q11EdgeS000G013082P08AtanDown * q11EdgeS000G013082P08AtanDown) := pow_two q11EdgeS000G013082P08AtanDown
  have hBridge10 : (q11EdgeS000G013082P08AtanDown ^ 2) = N3.frac (508446920504297436025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33980370239610923616074716358909920151102637455944182036513797291886536115894256689260201758429697265625 : Int) * (508446920504297436025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (17277214605926049697964455695729964392901467014489995694032547667093821181430166557807782561069288512089745886271640869140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082P08AtanP5 * (q11EdgeS000G013082P08AtanDown ^ 2)) = N3.frac (17277214605926049697964455695729964392901467014489995694032547667093821181430166557807782561069288512089745886271640869140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17277214605926049697964455695729964392901467014489995694032547667093821181430166557807782561069288512089745886271640869140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (17277214605926049697964455695729964392901467014489995694032547667093821181430166557807782561069288512089745886271640869140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082P08AtanP5 * (q11EdgeS000G013082P08AtanDown ^ 2)) = q11EdgeS000G013082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P08AtanDown ^ 2) 5 q11EdgeS000G013082P08AtanP5 q11EdgeS000G013082P08AtanP6 q11EdgeS000G013082P08AtanP5_exact hBridge19
def q11EdgeS000G013082P08AtanSeries : QI := ⟨((6967789953438781347881820523624186966249106175549184987216835438646569614958455354972785238481666186684691986039590923070416169317871692486402929895208706645 : Rat) / (99 * 2 ^ 520)), ((6967789953747834454369037356039282488444022411256803899069146897819465769341323598602478490946745420327607937066838771957469114734738173616524307794340027819 : Rat) / (99 * 2 ^ 520))⟩
def q11EdgeS000G013082P08AtanShifted : QI := ⟨((6967789953438781347881820523624186966249106175549184987216835438646569614958455354972785238481666186684691986039590923070416169317871692486402929895208706645 : Rat) / (99 * 2 ^ 520)), ((6967789953747834454369037356039282488444022411256803899069146897819465769341323598602478490946745420327607937066838771957469114734738173616524307794340027819 : Rat) / (99 * 2 ^ 520))⟩
def q11EdgeS000G013082P08AtanPositive : QI := ⟨((50239616204076636096764751795323970709054619763110861400889497394608467254138459208455575835840581878929531135896501734388237555177863518796747624327283738533343520935927877 : Rat) / (9441375732421875 * 2 ^ 520)), ((50239616204106109697933027080405588200457525864669571855174784936566166480823792264884305388143514532980668055117517459642671547800835815844773620528709404438114569672695739 : Rat) / (9441375732421875 * 2 ^ 520))⟩
def q11EdgeS000G013082P08AtanValue : QI := ⟨((852281609471 : Rat) / 549755813888), ((3329225037 : Rat) / 2147483648)⟩
private theorem root158SharedFracBridge_88142a4756afd62b : q11EdgeS000G013082P08AtanSeries.lo = N3.frac (6967789953438781347881820523624186966249106175549184987216835438646569614958455354972785238481666186684691986039590923070416169317871692486402929895208706645) (((99 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G013082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f4a533f64b5cdb79 : q11EdgeS000G013082P08AtanSeries.hi = N3.frac (6967789953747834454369037356039282488444022411256803899069146897819465769341323598602478490946745420327607937066838771957469114734738173616524307794340027819) (((99 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G013082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P08AtanSeries_exact : atser q11EdgeS000G013082P08AtanRatio = q11EdgeS000G013082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G013082P08AtanRatio q11EdgeS000G013082P08AtanDown q11EdgeS000G013082P08AtanUp q11EdgeS000G013082P08AtanH0 q11EdgeS000G013082P08AtanP6 q11EdgeS000G013082P08AtanSeries
    q11EdgeS000G013082P08AtanDown_exact q11EdgeS000G013082P08AtanUp_exact q11EdgeS000G013082P08AtanH0_exact q11EdgeS000G013082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082P08AtanDown = N3.frac (22548767605) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G013082P08AtanUp = N3.frac (11274383803) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G013082P08AtanH0 = N3.frac (255606907782768970394031144862151638858713850007283930609051623207321860326384295862197695322673262845005625444614707458399) (((99 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d3ee2c53c0457f50
  have hBridge7 : q11EdgeS000G013082P08AtanP6 = N3.frac (17277214605926049697964455695729964392901467014489995694032547667093821181430166557807782561069288512089745886271640869140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b4ca848120713858
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (22548767605 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22548767605 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G013082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt15 : (22548767605 : Int) * (255606907782768970394031144862151638858713850007283930609051623207321860326384295862197695322673262845005625444614707458399 : Int) * (((99 * 2 ^ 440 : Nat) : Int) : Int) = (5763620761826323336820133564628747064895026033009072908554451161149925362935908937318258936397554891239112983068291837244499256364395 : Int) * 1099511627776 * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G013082P08AtanDown * q11EdgeS000G013082P08AtanH0) = N3.frac (5763620761826323336820133564628747064895026033009072908554451161149925362935908937318258936397554891239112983068291837244499256364395) (((99 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (22548767605 : Int) * (17277214605926049697964455695729964392901467014489995694032547667093821181430166557807782561069288512089745886271640869140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (389579897010738150455080953033333557930460091373308080502190602651383479551495367248450487229923106961807912893043989860272169189453125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G013082P08AtanDown * q11EdgeS000G013082P08AtanP6) = N3.frac (389579897010738150455080953033333557930460091373308080502190602651383479551495367248450487229923106961807912893043989860272169189453125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (389579897010738150455080953033333557930460091373308080502190602651383479551495367248450487229923106961807912893043989860272169189453125 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (29967684385441396188852381002564119840804622413331390807860815588567959965499643634496191325378700535523685607157229989251705322265625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G013082P08AtanDown * q11EdgeS000G013082P08AtanP6) / (13 : Rat)) = N3.frac (29967684385441396188852381002564119840804622413331390807860815588567959965499643634496191325378700535523685607157229989251705322265625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((99 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : ((5763620761826323336820133564628747064895026033009072908554451161149925362935908937318258936397554891239112983068291837244499256364395 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (29967684385441396188852381002564119840804622413331390807860815588567959965499643634496191325378700535523685607157229989251705322265625 : Int) * ((99 * 2 ^ 440 : Nat) : Int)) * (((99 * 2 ^ 520 : Nat) : Int) : Int) = (6967789953438781347881820523624186966249106175549184987216835438646569614958455354972785238481666186684691986039590923070416169317871692486402929895208706645 : Int) * ((99 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G013082P08AtanDown * q11EdgeS000G013082P08AtanH0) - ((q11EdgeS000G013082P08AtanDown * q11EdgeS000G013082P08AtanP6) / (13 : Rat))) = N3.frac (6967789953438781347881820523624186966249106175549184987216835438646569614958455354972785238481666186684691986039590923070416169317871692486402929895208706645) (((99 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((99 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt37 : ((5763620761826323336820133564628747064895026033009072908554451161149925362935908937318258936397554891239112983068291837244499256364395 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (29967684385441396188852381002564119840804622413331390807860815588567959965499643634496191325378700535523685607157229989251705322265625 : Int) * ((99 * 2 ^ 440 : Nat) : Int)) * (((99 * 2 ^ 520 : Nat) : Int) : Int) = (6967789953438781347887754125132504362694498946987692682945314753884409230338411796459321694554835116124322231922015905776449859068088824024274767549017300395 : Int) * ((99 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G013082P08AtanDown * q11EdgeS000G013082P08AtanH0) + ((q11EdgeS000G013082P08AtanDown * q11EdgeS000G013082P08AtanP6) / (13 : Rat))) = N3.frac (6967789953438781347887754125132504362694498946987692682945314753884409230338411796459321694554835116124322231922015905776449859068088824024274767549017300395) (((99 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((11274383803 : Int) * 1099511627776 - (22548767605 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G013082P08AtanUp - q11EdgeS000G013082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((99 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((99 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt47 : ((6967789953438781347887754125132504362694498946987692682945314753884409230338411796459321694554835116124322231922015905776449859068088824024274767549017300395 : Int) * 1099511627776 + (1 : Int) * ((99 * 2 ^ 520 : Nat) : Int)) * (((99 * 2 ^ 520 : Nat) : Int) : Int) = (6967789953747834454369037356039282488444022411256803899069146897819465769341323598602478490946745420327607937066838771957469114734738173616524307794340027819 : Int) * ((99 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G013082P08AtanDown * q11EdgeS000G013082P08AtanH0) + ((q11EdgeS000G013082P08AtanDown * q11EdgeS000G013082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G013082P08AtanUp - q11EdgeS000G013082P08AtanDown)) = N3.frac (6967789953747834454369037356039282488444022411256803899069146897819465769341323598602478490946745420327607937066838771957469114734738173616524307794340027819) (((99 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G013082P08AtanSeries.lo = N3.frac (6967789953438781347881820523624186966249106175549184987216835438646569614958455354972785238481666186684691986039590923070416169317871692486402929895208706645) (((99 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_88142a4756afd62b
  have hBridge52 : q11EdgeS000G013082P08AtanSeries.hi = N3.frac (6967789953747834454369037356039282488444022411256803899069146897819465769341323598602478490946745420327607937066838771957469114734738173616524307794340027819) (((99 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f4a533f64b5cdb79
  have hInt53 : (((99 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt54 : (((99 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt55 : (6967789953438781347881820523624186966249106175549184987216835438646569614958455354972785238481666186684691986039590923070416169317871692486402929895208706645 : Int) * ((99 * 2 ^ 520 : Nat) : Int) = (6967789953438781347881820523624186966249106175549184987216835438646569614958455354972785238481666186684691986039590923070416169317871692486402929895208706645 : Int) * ((99 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G013082P08AtanDown * q11EdgeS000G013082P08AtanH0) - ((q11EdgeS000G013082P08AtanDown * q11EdgeS000G013082P08AtanP6) / (13 : Rat))) = q11EdgeS000G013082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((99 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt58 : (((99 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt59 : (6967789953747834454369037356039282488444022411256803899069146897819465769341323598602478490946745420327607937066838771957469114734738173616524307794340027819 : Int) * ((99 * 2 ^ 520 : Nat) : Int) = (6967789953747834454369037356039282488444022411256803899069146897819465769341323598602478490946745420327607937066838771957469114734738173616524307794340027819 : Int) * ((99 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G013082P08AtanDown * q11EdgeS000G013082P08AtanH0) + ((q11EdgeS000G013082P08AtanDown * q11EdgeS000G013082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G013082P08AtanUp - q11EdgeS000G013082P08AtanDown)) = q11EdgeS000G013082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f9aec57ce602ceee : q11EdgeS000G013082P08AtanShifted.lo = N3.frac (6967789953438781347881820523624186966249106175549184987216835438646569614958455354972785238481666186684691986039590923070416169317871692486402929895208706645) (((99 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G013082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bc10c9e0fa61f1eb : q11EdgeS000G013082P08AtanShifted.hi = N3.frac (6967789953747834454369037356039282488444022411256803899069146897819465769341323598602478490946745420327607937066838771957469114734738173616524307794340027819) (((99 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G013082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P08AtanShifted_exact : atanS q11EdgeS000G013082P08AtanReduced = q11EdgeS000G013082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G013082P08AtanReduced q11EdgeS000G013082P08AtanRatio q11EdgeS000G013082P08AtanIndex q11EdgeS000G013082P08AtanSeries q11EdgeS000G013082P08AtanShifted
    q11EdgeS000G013082P08AtanIndex_exact q11EdgeS000G013082P08AtanRatio_exact q11EdgeS000G013082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082P08AtanSeries.lo = N3.frac (6967789953438781347881820523624186966249106175549184987216835438646569614958455354972785238481666186684691986039590923070416169317871692486402929895208706645) (((99 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_88142a4756afd62b
  have hBridge5 : q11EdgeS000G013082P08AtanSeries.hi = N3.frac (6967789953747834454369037356039282488444022411256803899069146897819465769341323598602478490946745420327607937066838771957469114734738173616524307794340027819) (((99 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f4a533f64b5cdb79
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((99 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt8 : (((99 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt9 : ((0 : Int) * ((99 * 2 ^ 520 : Nat) : Int) + (6967789953438781347881820523624186966249106175549184987216835438646569614958455354972785238481666186684691986039590923070416169317871692486402929895208706645 : Int) * 1) * (((99 * 2 ^ 520 : Nat) : Int) : Int) = (6967789953438781347881820523624186966249106175549184987216835438646569614958455354972785238481666186684691986039590923070416169317871692486402929895208706645 : Int) * 1 * ((99 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G013082P08AtanSeries.lo) = N3.frac (6967789953438781347881820523624186966249106175549184987216835438646569614958455354972785238481666186684691986039590923070416169317871692486402929895208706645) (((99 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((99 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt13 : (((99 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : ((0 : Int) * ((99 * 2 ^ 520 : Nat) : Int) + (6967789953747834454369037356039282488444022411256803899069146897819465769341323598602478490946745420327607937066838771957469114734738173616524307794340027819 : Int) * 1) * (((99 * 2 ^ 520 : Nat) : Int) : Int) = (6967789953747834454369037356039282488444022411256803899069146897819465769341323598602478490946745420327607937066838771957469114734738173616524307794340027819 : Int) * 1 * ((99 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G013082P08AtanSeries.hi) = N3.frac (6967789953747834454369037356039282488444022411256803899069146897819465769341323598602478490946745420327607937066838771957469114734738173616524307794340027819) (((99 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G013082P08AtanShifted.lo = N3.frac (6967789953438781347881820523624186966249106175549184987216835438646569614958455354972785238481666186684691986039590923070416169317871692486402929895208706645) (((99 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f9aec57ce602ceee
  have hBridge17 : q11EdgeS000G013082P08AtanShifted.hi = N3.frac (6967789953747834454369037356039282488444022411256803899069146897819465769341323598602478490946745420327607937066838771957469114734738173616524307794340027819) (((99 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bc10c9e0fa61f1eb
  have hInt18 : (((99 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt19 : (((99 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt20 : (6967789953438781347881820523624186966249106175549184987216835438646569614958455354972785238481666186684691986039590923070416169317871692486402929895208706645 : Int) * ((99 * 2 ^ 520 : Nat) : Int) = (6967789953438781347881820523624186966249106175549184987216835438646569614958455354972785238481666186684691986039590923070416169317871692486402929895208706645 : Int) * ((99 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G013082P08AtanSeries.lo) = q11EdgeS000G013082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((99 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (((99 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt24 : (6967789953747834454369037356039282488444022411256803899069146897819465769341323598602478490946745420327607937066838771957469114734738173616524307794340027819 : Int) * ((99 * 2 ^ 520 : Nat) : Int) = (6967789953747834454369037356039282488444022411256803899069146897819465769341323598602478490946745420327607937066838771957469114734738173616524307794340027819 : Int) * ((99 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G013082P08AtanSeries.hi) = q11EdgeS000G013082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G013082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_2f0b194c3716bd34 : q11EdgeS000G013082P08AtanPositive.lo = N3.frac (50239616204076636096764751795323970709054619763110861400889497394608467254138459208455575835840581878929531135896501734388237555177863518796747624327283738533343520935927877) (((9441375732421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G013082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b2324a09ecae3553 : q11EdgeS000G013082P08AtanPositive.hi = N3.frac (50239616204106109697933027080405588200457525864669571855174784936566166480823792264884305388143514532980668055117517459642671547800835815844773620528709404438114569672695739) (((9441375732421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G013082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P08AtanPositive_exact : atanP q11EdgeS000G013082P08AtanMagnitude = q11EdgeS000G013082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G013082P08AtanMagnitude q11EdgeS000G013082P08AtanReduced q11EdgeS000G013082P08AtanShifted q11EdgeS000G013082P08AtanPositive
    q11EdgeS000G013082P08AtanReduced_exact q11EdgeS000G013082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082P08AtanMagnitude = N3.frac (14453123370740215831) (296404432500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (296404432500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 296404432499999999 rfl
  have hInt7 : (1 : Int) * 296404432500000000 < (14453123370740215831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14156718938240215830 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G013082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G013082P08AtanShifted.lo = N3.frac (6967789953438781347881820523624186966249106175549184987216835438646569614958455354972785238481666186684691986039590923070416169317871692486402929895208706645) (((99 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f9aec57ce602ceee
  have hBridge24 : q11EdgeS000G013082P08AtanShifted.hi = N3.frac (6967789953747834454369037356039282488444022411256803899069146897819465769341323598602478490946745420327607937066838771957469114734738173616524307794340027819) (((99 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bc10c9e0fa61f1eb
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((99 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (((9441375732421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt33 : ((157079632679489661923 : Int) * ((99 * 2 ^ 520 : Nat) : Int) - (6967789953747834454369037356039282488444022411256803899069146897819465769341323598602478490946745420327607937066838771957469114734738173616524307794340027819 : Int) * 100000000000000000000) * (((9441375732421875 * 2 ^ 520 : Nat) : Int) : Int) = (50239616204076636096764751795323970709054619763110861400889497394608467254138459208455575835840581878929531135896501734388237555177863518796747624327283738533343520935927877 : Int) * 100000000000000000000 * ((99 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G013082P08AtanShifted.hi) = N3.frac (50239616204076636096764751795323970709054619763110861400889497394608467254138459208455575835840581878929531135896501734388237555177863518796747624327283738533343520935927877) (((9441375732421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((99 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt42 : (((9441375732421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt43 : ((314159265358979323847 : Int) * ((99 * 2 ^ 520 : Nat) : Int) - (6967789953438781347881820523624186966249106175549184987216835438646569614958455354972785238481666186684691986039590923070416169317871692486402929895208706645 : Int) * 200000000000000000000) * (((9441375732421875 * 2 ^ 520 : Nat) : Int) : Int) = (50239616204106109697933027080405588200457525864669571855174784936566166480823792264884305388143514532980668055117517459642671547800835815844773620528709404438114569672695739 : Int) * 200000000000000000000 * ((99 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G013082P08AtanShifted.lo) = N3.frac (50239616204106109697933027080405588200457525864669571855174784936566166480823792264884305388143514532980668055117517459642671547800835815844773620528709404438114569672695739) (((9441375732421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G013082P08AtanPositive.lo = N3.frac (50239616204076636096764751795323970709054619763110861400889497394608467254138459208455575835840581878929531135896501734388237555177863518796747624327283738533343520935927877) (((9441375732421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2f0b194c3716bd34
  have hBridge46 : q11EdgeS000G013082P08AtanPositive.hi = N3.frac (50239616204106109697933027080405588200457525864669571855174784936566166480823792264884305388143514532980668055117517459642671547800835815844773620528709404438114569672695739) (((9441375732421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b2324a09ecae3553
  have hInt47 : (((9441375732421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt48 : (((9441375732421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt49 : (50239616204076636096764751795323970709054619763110861400889497394608467254138459208455575835840581878929531135896501734388237555177863518796747624327283738533343520935927877 : Int) * ((9441375732421875 * 2 ^ 520 : Nat) : Int) = (50239616204076636096764751795323970709054619763110861400889497394608467254138459208455575835840581878929531135896501734388237555177863518796747624327283738533343520935927877 : Int) * ((9441375732421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G013082P08AtanShifted.hi) = q11EdgeS000G013082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((9441375732421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt52 : (((9441375732421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt53 : (50239616204106109697933027080405588200457525864669571855174784936566166480823792264884305388143514532980668055117517459642671547800835815844773620528709404438114569672695739 : Int) * ((9441375732421875 * 2 ^ 520 : Nat) : Int) = (50239616204106109697933027080405588200457525864669571855174784936566166480823792264884305388143514532980668055117517459642671547800835815844773620528709404438114569672695739 : Int) * ((9441375732421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G013082P08AtanShifted.lo) = q11EdgeS000G013082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G013082P08AtanValue_exact : atanI q11EdgeS000G013082P08AtanArgument = q11EdgeS000G013082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G013082P08AtanArgument q11EdgeS000G013082P08AtanMagnitude q11EdgeS000G013082P08AtanPositive q11EdgeS000G013082P08AtanValue
    q11EdgeS000G013082P08AtanMagnitude_exact q11EdgeS000G013082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082P08AtanArgument = N3.frac (14453123370740215831) (296404432500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (296404432500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 296404432499999999 rfl
  have hInt7 : (0 : Int) * 296404432500000000 ≤ (14453123370740215831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14453123370740215831 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G013082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G013082P08AtanPositive.lo = N3.frac (50239616204076636096764751795323970709054619763110861400889497394608467254138459208455575835840581878929531135896501734388237555177863518796747624327283738533343520935927877) (((9441375732421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2f0b194c3716bd34
  have hBridge10 : q11EdgeS000G013082P08AtanPositive.hi = N3.frac (50239616204106109697933027080405588200457525864669571855174784936566166480823792264884305388143514532980668055117517459642671547800835815844773620528709404438114569672695739) (((9441375732421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b2324a09ecae3553
  have hInt11 : 0 < ((9441375732421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 9441375732421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt12 : (1704563218942 : Int) * ((9441375732421875 * 2 ^ 520 : Nat) : Int) ≤ (50239616204076636096764751795323970709054619763110861400889497394608467254138459208455575835840581878929531135896501734388237555177863518796747624327283738533343520935927877 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 31226652917590154966194603956500832431822570422221613712861458353967792068862345229906796688238480155047008639397802281667938261013600852430979727925408756045195041205911552 rfl
  have hInt13 : (50239616204076636096764751795323970709054619763110861400889497394608467254138459208455575835840581878929531135896501734388237555177863518796747624327283738533343520935927877 : Int) * 1099511627776 < ((1704563218942 : Int)+1) * ((9441375732421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1179914100581649546935974042092399175122185833604727703023126190183932515543932863437577225787971000746769533465042421323312578790664538796972695209413643954804958794088447 rfl
  have hBridge14 : (rdn q11EdgeS000G013082P08AtanPositive.lo) = N3.frac (1704563218942) 1099511627776 := root129_rdn_cert (1704563218942 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((9441375732421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 9441375732421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt16 : ((1704563218944 : Int)-1) * ((9441375732421875 * 2 ^ 520 : Nat) : Int) < (50239616204106109697933027080405588200457525864669571855174784936566166480823792264884305388143514532980668055117517459642671547800835815844773620528709404438114569672695739 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 31226653096369324443623722945310574406577916589080212243100648278423033303109758520835634688481463795402052449130868569107733599838198192196553995610145957207455529869246463 rfl
  have hInt17 : (50239616204106109697933027080405588200457525864669571855174784936566166480823792264884305388143514532980668055117517459642671547800835815844773620528709404438114569672695739 : Int) * 1099511627776 ≤ (1704563218944 : Int) * ((9441375732421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1179913921802480069506855053282657200366839666746129172783936265728691281296519572508739225544987360391725723731976133883517239966067199031398427524676442792544470130753536 rfl
  have hBridge18 : (rup q11EdgeS000G013082P08AtanPositive.hi) = N3.frac (1704563218944) 1099511627776 := root129_rup_cert (1704563218944 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G013082P08AtanValue.lo = N3.frac (852281609471) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G013082P08AtanValue.hi = N3.frac (3329225037) (2147483648) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1704563218942 : Int) * 549755813888 = (852281609471 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G013082P08AtanPositive.lo) = q11EdgeS000G013082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1704563218944 : Int) * 2147483648 = (3329225037 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G013082P08AtanPositive.hi) = q11EdgeS000G013082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G013082P08 : EV := ⟨⟨((-32689893841 : Rat) / 34359738368), ((-1046076600929 : Rat) / 1099511627776)⟩, ⟨((39935616373 : Rat) / 274877906944), ((319484934413 : Rat) / 2199023255552)⟩, ⟨((852281609471 : Rat) / 549755813888), ((3329225037 : Rat) / 2147483648)⟩⟩
theorem q11EdgeS000G013082P08AtU_exact : edge q11EdgeS000G013082P08U q11EdgeS000G013082Y = q11EdgeS000G013082P08 := by
  refine q11Edge082_exact q11EdgeS000G013082P08U q11EdgeS000G013082Y q11EdgeS000G013082P08LogArgument q11EdgeS000G013082P08AtanArgument q11EdgeS000G013082P08LogValue q11EdgeS000G013082P08AtanValue q11EdgeS000G013082P08
    q11EdgeS000G013082P08LogArgument_exact q11EdgeS000G013082P08AtanArgument_exact q11EdgeS000G013082P08LogValue_exact q11EdgeS000G013082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082P08U = N3.frac (14453123370740215831) (12501340258005845000) := rfl
  have hBridge5 : q11EdgeS000G013082Y = N3.frac (59280886500000) (2500268051601169) := rfl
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
  have hInt17 : 0 < (12501340258005845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12501340258005844999 rfl
  have hInt18 : (0 : Int) * 12501340258005845000 ≤ (14453123370740215831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14453123370740215831 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G013082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (2500268051601169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2500268051601168 rfl
  have hInt22 : (0 : Int) * 2500268051601169 ≤ (59280886500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59280886500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G013082P08LogValue.lo = N3.frac (39935616373) (137438953472) := rfl
  have hBridge25 : q11EdgeS000G013082P08LogValue.hi = N3.frac (319484934413) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (39935616373 : Int) * (274877906944 : Int) = (39935616373 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P08LogValue.lo) = N3.frac (39935616373) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (319484934413 : Int) * (2199023255552 : Int) = (319484934413 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P08LogValue.hi) = N3.frac (319484934413) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G013082P08AtanValue.lo = N3.frac (852281609471) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G013082P08AtanValue.hi = N3.frac (3329225037) (2147483648) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((39935616373 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-234942290571 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P08LogValue.lo) - (1 : Rat)) = N3.frac (-234942290571) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (3436342244115411612918087680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14453123370740215831 : Int) * (-234942290571 : Int) * (3436342244115411612918087680000 : Int) = (-3395649910626958747122056229501 : Int) * 12501340258005845000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS000G013082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P08LogValue.lo) - (1 : Rat))) = N3.frac (-3395649910626958747122056229501) (3436342244115411612918087680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (42954278051442645161476096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (59280886500000 : Int) * (852281609471 : Int) * (42954278051442645161476096 : Int) = (1578875292408989876296875 : Int) * 2500268051601169 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G013082Y * q11EdgeS000G013082P08AtanValue.lo) = N3.frac (1578875292408989876296875) (42954278051442645161476096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3436342244115411612918087680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (42954278051442645161476096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (3436342244115411612918087680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3395649910626958747122056229501 : Int) * 42954278051442645161476096 + (1578875292408989876296875 : Int) * 3436342244115411612918087680000) * (3436342244115411612918087680000 : Int) = (-3269339887234239557018306229501 : Int) * 3436342244115411612918087680000 * 42954278051442645161476096 := rfl
  have hBridge57 : ((q11EdgeS000G013082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082P08AtanValue.lo)) = N3.frac (-3269339887234239557018306229501) (3436342244115411612918087680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((319484934413 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1879538321139 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1879538321139) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (27490737952923292903344701440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14453123370740215831 : Int) * (-1879538321139 : Int) * (27490737952923292903344701440000 : Int) = (-27165199235455909938708249751509 : Int) * 12501340258005845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G013082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P08LogValue.hi) - (1 : Rat))) = N3.frac (-27165199235455909938708249751509) (27490737952923292903344701440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (167790148638447832662016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (59280886500000 : Int) * (3329225037 : Int) * (167790148638447832662016 : Int) = (6167481610979853140625 : Int) * 2500268051601169 * 2147483648 := rfl
  have hBridge72 : (q11EdgeS000G013082Y * q11EdgeS000G013082P08AtanValue.hi) = N3.frac (6167481610979853140625) (167790148638447832662016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (27490737952923292903344701440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (167790148638447832662016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1617102232524899582549688320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-27165199235455909938708249751509 : Int) * 167790148638447832662016 + (6167481610979853140625 : Int) * 27490737952923292903344701440000) * (1617102232524899582549688320000 : Int) = (-1538512885194880635302838220677 : Int) * 27490737952923292903344701440000 * 167790148638447832662016 := rfl
  have hBridge77 : ((q11EdgeS000G013082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082P08AtanValue.hi)) = N3.frac (-1538512885194880635302838220677) (1617102232524899582549688320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3436342244115411612918087680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-1046076602912 : Int) * 3436342244115411612918087680000 ≤ (-3269339887234239557018306229501 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1325384567220808184673781940224 rfl
  have hInt80 : (-3269339887234239557018306229501 : Int) * 1099511627776 < ((-1046076602912 : Int)+1) * 3436342244115411612918087680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2110957676894603428244305739775 rfl
  have hBridge81 : (rdn ((q11EdgeS000G013082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082P08AtanValue.lo))) = N3.frac (-1046076602912) 1099511627776 := root129_rdn_cert (-1046076602912 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1617102232524899582549688320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-1046076600929 : Int)-1) * 1617102232524899582549688320000 < (-1538512885194880635302838220677 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 988028599309237887166366875647 rfl
  have hInt84 : (-1538512885194880635302838220677 : Int) * 1099511627776 ≤ (-1046076600929 : Int) * 1617102232524899582549688320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 629073633215661695383321444352 rfl
  have hBridge85 : (rup ((q11EdgeS000G013082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082P08AtanValue.hi))) = N3.frac (-1046076600929) 1099511627776 := root129_rup_cert (-1046076600929 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G013082P08.g.lo = N3.frac (-32689893841) (34359738368) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-1046076602912 : Int) * 34359738368 = (-32689893841 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G013082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082P08AtanValue.lo))) = q11EdgeS000G013082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G013082P08.g.hi = N3.frac (-1046076600929) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-1046076600929 : Int) * 1099511627776 = (-1046076600929 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G013082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082P08AtanValue.hi))) = q11EdgeS000G013082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G013082P08.l.lo = N3.frac (39935616373) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (39935616373 : Int) * 274877906944 = (39935616373 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P08LogValue.lo) = q11EdgeS000G013082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G013082P08.l.hi = N3.frac (319484934413) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (319484934413 : Int) * 2199023255552 = (319484934413 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P08LogValue.hi) = q11EdgeS000G013082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G013082P08.a.lo = N3.frac (852281609471) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (852281609471 : Int) * 549755813888 = (852281609471 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G013082P08AtanValue.lo = q11EdgeS000G013082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G013082P08.a.hi = N3.frac (3329225037) (2147483648) := rfl
  have hInt112 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (3329225037 : Int) * 2147483648 = (3329225037 : Int) * 2147483648 := rfl
  have hBridge115 : q11EdgeS000G013082P08AtanValue.hi = q11EdgeS000G013082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G013082P08_exact : edge (q11EdgeS000G013082X - pinnedEdge 8) q11EdgeS000G013082Y = q11EdgeS000G013082P08 := by
  rw [q11EdgeS000G013082P08U_exact]
  exact q11EdgeS000G013082P08AtU_exact

end Li2Lean.P0.Q11Data
end
