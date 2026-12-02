/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G021.Coordinates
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
def q11EdgeS000G021082F00U : Rat := ((908279730712246450941 : Rat) / 312584993459824045000)
def q11EdgeS000G021082F00LogArgument : Rat := ((825111354911043202060750708738050319785481 : Rat) / 97709378136278240986551522360162025000000)
def q11EdgeS000G021082F00AtanArgument : Rat := ((908279730712246450941 : Rat) / 11801935787500000000)
theorem q11EdgeS000G021082F00U_exact : q11EdgeS000G021082X + frequencyEdge 0 = q11EdgeS000G021082F00U := by
  have hBridge1 : q11EdgeS000G021082X = N3.frac (751987233982334428441) (312584993459824045000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751987233982334428441 : Int) * 2 + (1 : Int) * 312584993459824045000) * (312584993459824045000 : Int) = (908279730712246450941 : Int) * 312584993459824045000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G021082X + frequencyEdge 0) = N3.frac (908279730712246450941) (312584993459824045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G021082F00U = N3.frac (908279730712246450941) (312584993459824045000) := rfl
  have hInt9 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (908279730712246450941 : Int) * 312584993459824045000 = (908279730712246450941 : Int) * 312584993459824045000 := rfl
  have hBridge12 : (q11EdgeS000G021082X + frequencyEdge 0) = q11EdgeS000G021082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G021082F00LogArgument_exact : q11EdgeS000G021082F00U ^ 2 + q11EdgeS000G021082Y ^ 2 = q11EdgeS000G021082F00LogArgument := by
  have hBridge1 : q11EdgeS000G021082F00U = N3.frac (908279730712246450941) (312584993459824045000) := rfl
  have hInt2 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97709378136278240986551522360162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (908279730712246450941 : Int) * (908279730712246450941 : Int) * (97709378136278240986551522360162025000000 : Int) = (824972069222710928815594458738050319785481 : Int) * 312584993459824045000 * 312584993459824045000 := rfl
  have hBridge6 : (q11EdgeS000G021082F00U * q11EdgeS000G021082F00U) = N3.frac (824972069222710928815594458738050319785481) (97709378136278240986551522360162025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F00U ^ 2) = (q11EdgeS000G021082F00U * q11EdgeS000G021082F00U) := pow_two q11EdgeS000G021082F00U
  have hBridge8 : (q11EdgeS000G021082F00U ^ 2) = N3.frac (824972069222710928815594458738050319785481) (97709378136278240986551522360162025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082Y = N3.frac (2360387157500000) (62516998691964809) := rfl
  have hInt10 : (62516998691964809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62516998691964809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3908375125451129639462060894406481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2360387157500000 : Int) * (2360387157500000 : Int) * (3908375125451129639462060894406481 : Int) = (5571427533290929806250000000000 : Int) * 62516998691964809 * 62516998691964809 := rfl
  have hBridge14 : (q11EdgeS000G021082Y * q11EdgeS000G021082Y) = N3.frac (5571427533290929806250000000000) (3908375125451129639462060894406481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G021082Y ^ 2) = (q11EdgeS000G021082Y * q11EdgeS000G021082Y) := pow_two q11EdgeS000G021082Y
  have hBridge16 : (q11EdgeS000G021082Y ^ 2) = N3.frac (5571427533290929806250000000000) (3908375125451129639462060894406481) := hBridge15.trans hBridge14
  have hInt17 : (97709378136278240986551522360162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3908375125451129639462060894406481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97709378136278240986551522360162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((824972069222710928815594458738050319785481 : Int) * 3908375125451129639462060894406481 + (5571427533290929806250000000000 : Int) * 97709378136278240986551522360162025000000) * (97709378136278240986551522360162025000000 : Int) = (825111354911043202060750708738050319785481 : Int) * 97709378136278240986551522360162025000000 * 3908375125451129639462060894406481 := rfl
  have hBridge21 : ((q11EdgeS000G021082F00U ^ 2) + (q11EdgeS000G021082Y ^ 2)) = N3.frac (825111354911043202060750708738050319785481) (97709378136278240986551522360162025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G021082F00LogArgument = N3.frac (825111354911043202060750708738050319785481) (97709378136278240986551522360162025000000) := rfl
  have hInt23 : (97709378136278240986551522360162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97709378136278240986551522360162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (825111354911043202060750708738050319785481 : Int) * 97709378136278240986551522360162025000000 = (825111354911043202060750708738050319785481 : Int) * 97709378136278240986551522360162025000000 := rfl
  have hBridge26 : ((q11EdgeS000G021082F00U ^ 2) + (q11EdgeS000G021082Y ^ 2)) = q11EdgeS000G021082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G021082F00AtanArgument_exact : q11EdgeS000G021082F00U / q11EdgeS000G021082Y = q11EdgeS000G021082F00AtanArgument := by
  have hBridge1 : q11EdgeS000G021082F00U = N3.frac (908279730712246450941) (312584993459824045000) := rfl
  have hBridge2 : q11EdgeS000G021082Y = N3.frac (2360387157500000) (62516998691964809) := rfl
  have hInt3 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62516998691964809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11801935787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2360387157500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (908279730712246450941 : Int) * 62516998691964809 * (11801935787500000000 : Int) = (908279730712246450941 : Int) * 312584993459824045000 * (2360387157500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G021082F00U / q11EdgeS000G021082Y) = N3.frac (908279730712246450941) (11801935787500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G021082F00AtanArgument = N3.frac (908279730712246450941) (11801935787500000000) := rfl
  have hInt10 : (11801935787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (11801935787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (908279730712246450941 : Int) * 11801935787500000000 = (908279730712246450941 : Int) * 11801935787500000000 := rfl
  have hBridge13 : (q11EdgeS000G021082F00U / q11EdgeS000G021082Y) = q11EdgeS000G021082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G021082F00LogK : Int := 3
def q11EdgeS000G021082F00LogDown : Rat := ((580304794073 : Rat) / 549755813888)
def q11EdgeS000G021082F00LogUp : Rat := ((1160609588147 : Rat) / 1099511627776)
def q11EdgeS000G021082F00LogY : Rat := ((30548980185 : Rat) / 1130060607961)
theorem q11EdgeS000G021082F00LogK_exact : logRed q11EdgeS000G021082F00LogArgument = q11EdgeS000G021082F00LogK := by
  have hBridge1 : q11EdgeS000G021082F00LogArgument = N3.frac (825111354911043202060750708738050319785481) (97709378136278240986551522360162025000000) := rfl
  have hInt2 : (97709378136278240986551522360162025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-394148296653075749350969572533542187079 : Int) * 825111354911043202060750708738050319785481 + (3328403488902673736394008058438073510834 : Int) * 97709378136278240986551522360162025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G021082F00LogArgument.num = (825111354911043202060750708738050319785481 : Int) ∧ q11EdgeS000G021082F00LogArgument.den = (97709378136278240986551522360162025000000 : Nat) := N3.canonical hInt2 (-394148296653075749350969572533542187079) (3328403488902673736394008058438073510834) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 825111354911043202060750708738050319785481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (825111354911043202060750708738050319785481 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 825111354911043202060750708738050319785481 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97709378136278240986551522360162025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97709378136278240986551522360162025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97709378136278240986551522360162025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (97709378136278240986551522360162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (781675025090225927892412178881296200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (825111354911043202060750708738050319785481 : Int) * 1 * (781675025090225927892412178881296200000000 : Int) = (825111354911043202060750708738050319785481 : Int) * 97709378136278240986551522360162025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS000G021082F00LogArgument / pow2z (3 : Int)) = N3.frac (825111354911043202060750708738050319785481) (781675025090225927892412178881296200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (781675025090225927892412178881296200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 781675025090225927892412178881296199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (825111354911043202060750708738050319785481 : Int) * 3 ≤ (4 : Int) * 781675025090225927892412178881296200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 651366035627774105387396589311033840643557 rfl
  have hBridge42 : (q11EdgeS000G021082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (781675025090225927892412178881296200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 781675025090225927892412178881296199999999 rfl
  have hInt45 : (2 : Int) * 781675025090225927892412178881296200000000 ≤ (825111354911043202060750708738050319785481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 911984014552677750397427768451558559356443 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G021082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 136 = 3 := rfl
  have he : (Nat.log2 q11EdgeS000G021082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G021082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 825111354911043202060750708738050319785481 : Int) - (Nat.log2 97709378136278240986551522360162025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G021082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS000G021082F00LogDown_exact : rdn (q11EdgeS000G021082F00LogArgument / pow2z q11EdgeS000G021082F00LogK) = q11EdgeS000G021082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G021082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G021082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G021082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082F00LogArgument = N3.frac (825111354911043202060750708738050319785481) (97709378136278240986551522360162025000000) := rfl
  have hInt10 : (97709378136278240986551522360162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (781675025090225927892412178881296200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (825111354911043202060750708738050319785481 : Int) * 1 * (781675025090225927892412178881296200000000 : Int) = (825111354911043202060750708738050319785481 : Int) * 97709378136278240986551522360162025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082F00LogArgument / pow2z q11EdgeS000G021082F00LogK) = N3.frac (825111354911043202060750708738050319785481) (781675025090225927892412178881296200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (781675025090225927892412178881296200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1160609588146 : Int) * 781675025090225927892412178881296200000000 ≤ (825111354911043202060750708738050319785481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 720632114772096675223712191296708241120256 rfl
  have hInt18 : (825111354911043202060750708738050319785481 : Int) * 1099511627776 < ((1160609588146 : Int)+1) * 781675025090225927892412178881296200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61042910318129252668699987584587958879743 rfl
  have hBridge19 : (rdn (q11EdgeS000G021082F00LogArgument / pow2z q11EdgeS000G021082F00LogK)) = N3.frac (1160609588146) 1099511627776 := root129_rdn_cert (1160609588146 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G021082F00LogDown = N3.frac (580304794073) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160609588146 : Int) * 549755813888 = (580304794073 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G021082F00LogArgument / pow2z q11EdgeS000G021082F00LogK)) = q11EdgeS000G021082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G021082F00LogUp_exact : rup (q11EdgeS000G021082F00LogArgument / pow2z q11EdgeS000G021082F00LogK) = q11EdgeS000G021082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G021082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G021082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G021082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082F00LogArgument = N3.frac (825111354911043202060750708738050319785481) (97709378136278240986551522360162025000000) := rfl
  have hInt10 : (97709378136278240986551522360162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (781675025090225927892412178881296200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (825111354911043202060750708738050319785481 : Int) * 1 * (781675025090225927892412178881296200000000 : Int) = (825111354911043202060750708738050319785481 : Int) * 97709378136278240986551522360162025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082F00LogArgument / pow2z q11EdgeS000G021082F00LogK) = N3.frac (825111354911043202060750708738050319785481) (781675025090225927892412178881296200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (781675025090225927892412178881296200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1160609588147 : Int)-1) * 781675025090225927892412178881296200000000 < (825111354911043202060750708738050319785481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 720632114772096675223712191296708241120255 rfl
  have hInt18 : (825111354911043202060750708738050319785481 : Int) * 1099511627776 ≤ (1160609588147 : Int) * 781675025090225927892412178881296200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61042910318129252668699987584587958879744 rfl
  have hBridge19 : (rup (q11EdgeS000G021082F00LogArgument / pow2z q11EdgeS000G021082F00LogK)) = N3.frac (1160609588147) 1099511627776 := root129_rup_cert (1160609588147 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G021082F00LogUp = N3.frac (1160609588147) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160609588147 : Int) * 1099511627776 = (1160609588147 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G021082F00LogArgument / pow2z q11EdgeS000G021082F00LogK)) = q11EdgeS000G021082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G021082F00LogY_exact : logCoordinate q11EdgeS000G021082F00LogDown = q11EdgeS000G021082F00LogY := by
  have hBridge1 : q11EdgeS000G021082F00LogDown = N3.frac (580304794073) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((580304794073 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (30548980185 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G021082F00LogDown - (1 : Rat)) = N3.frac (30548980185) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((580304794073 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1130060607961 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G021082F00LogDown + (1 : Rat)) = N3.frac (1130060607961) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1130060607961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1130060607961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30548980185 : Int) * 549755813888 * (1130060607961 : Int) = (30548980185 : Int) * 549755813888 * (1130060607961 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G021082F00LogDown - (1 : Rat)) / (q11EdgeS000G021082F00LogDown + (1 : Rat))) = N3.frac (30548980185) (1130060607961) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G021082F00LogDown = ((q11EdgeS000G021082F00LogDown - (1 : Rat)) / (q11EdgeS000G021082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G021082F00LogDown = N3.frac (30548980185) (1130060607961) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G021082F00LogY = N3.frac (30548980185) (1130060607961) := rfl
  have hInt23 : (1130060607961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1130060607961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (30548980185 : Int) * 1130060607961 = (30548980185 : Int) * 1130060607961 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G021082F00LogDown = q11EdgeS000G021082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G021082F00LogH0 : Rat := ((261585649313359087853588285398810420372315556561303556883265975124270131333275716845253798176387115081530534562459163801052 : Rat) / 261521915885314609168378603271953491450104830605738788364301411202705561754190567340108732850530367580032759013148706313277)
def q11EdgeS000G021082F00LogH1 : Rat := ((204877893292460820864081926277683671800563714391796136518586294646897121570990636409003349725232557 : Rat) / 614364158107912049878429047923495926593629636774367925076270894438035443643360764054005144473635111)
def q11EdgeS000G021082F00LogH2 : Rat := ((160445636527221143322410630800483435980898395170639728761706257380256805472 : Rat) / 801809408358138097477669215340907428577094886776384165270913733823904827985)
def q11EdgeS000G021082F00LogH3 : Rat := ((17949260321224258663164002235530788783046556984151 : Rat) / 125573405058965713892215965163500946908924872918957)
def q11EdgeS000G021082F00LogH4 : Rat := ((14055805916030126006060756 : Rat) / 126426660788853308721174579)
def q11EdgeS000G021082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G021082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G021082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G021082F00LogP1 : Rat := ((933240190343522634225 : Rat) / 1277036977665184936577521)
def q11EdgeS000G021082F00LogP2 : Rat := ((870937252872414356984886805724883141350625 : Rat) / 1630823442324230050548259287837674635180842505441)
def q11EdgeS000G021082F00LogP3 : Rat := ((812793647647916679622720317450340874577911798965809724350140625 : Rat) / 2082621839891267785656283676210149165135311394224374455249126581360791761)
def q11EdgeS000G021082F00LogP4 : Rat := ((758531698440947830116635450491528695966825909929288666836816450620600183749187890625 : Rat) / 2659585100034251298175017523478337344561167258763497511152687854710110145642254389844178114604481)
def q11EdgeS000G021082F00LogP5 : Rat := ((707892266634625663949734314184914232561402354565035411794529109684516118726130230564614279641971181640625 : Rat) / 3396388517991098820368553289246149239611751046827776472263654690944228074729747627793619907149745033506918948222710471601)
def q11EdgeS000G021082F00LogP6 : Rat := ((660633513656805731385158885496251403126982840965908220960153006022572936900305270136137545753749223942482116907473457275390625 : Rat) / 4337313727992089431404252929057578031802495744873845745713187505535315512911421254797797481149580542807167737148995341026245706871968976805481121)
theorem q11EdgeS000G021082F00LogH6_exact : hsum (q11EdgeS000G021082F00LogY ^ 2) 6 0 = q11EdgeS000G021082F00LogH6 := by
  have hBridge1 : q11EdgeS000G021082F00LogY = N3.frac (30548980185) (1130060607961) := rfl
  have hInt2 : (1130060607961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1130060607961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1277036977665184936577521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30548980185 : Int) * (30548980185 : Int) * (1277036977665184936577521 : Int) = (933240190343522634225 : Int) * 1130060607961 * 1130060607961 := rfl
  have hBridge6 : (q11EdgeS000G021082F00LogY * q11EdgeS000G021082F00LogY) = N3.frac (933240190343522634225) (1277036977665184936577521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F00LogY ^ 2) = (q11EdgeS000G021082F00LogY * q11EdgeS000G021082F00LogY) := pow_two q11EdgeS000G021082F00LogY
  have hBridge8 : (q11EdgeS000G021082F00LogY ^ 2) = N3.frac (933240190343522634225) (1277036977665184936577521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G021082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G021082F00LogH5_exact : hsum (q11EdgeS000G021082F00LogY ^ 2) 5 1 = q11EdgeS000G021082F00LogH5 := by
  have hBridge1 : q11EdgeS000G021082F00LogY = N3.frac (30548980185) (1130060607961) := rfl
  have hInt2 : (1130060607961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1130060607961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1277036977665184936577521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30548980185 : Int) * (30548980185 : Int) * (1277036977665184936577521 : Int) = (933240190343522634225 : Int) * 1130060607961 * 1130060607961 := rfl
  have hBridge6 : (q11EdgeS000G021082F00LogY * q11EdgeS000G021082F00LogY) = N3.frac (933240190343522634225) (1277036977665184936577521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F00LogY ^ 2) = (q11EdgeS000G021082F00LogY * q11EdgeS000G021082F00LogY) := pow_two q11EdgeS000G021082F00LogY
  have hBridge8 : (q11EdgeS000G021082F00LogY ^ 2) = N3.frac (933240190343522634225) (1277036977665184936577521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1277036977665184936577521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (933240190343522634225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1277036977665184936577521 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G021082F00LogY ^ 2) * q11EdgeS000G021082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G021082F00LogY ^ 2) * q11EdgeS000G021082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G021082F00LogY ^ 2) * q11EdgeS000G021082F00LogH6)) = q11EdgeS000G021082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082F00LogY ^ 2) 5 0 q11EdgeS000G021082F00LogH6 q11EdgeS000G021082F00LogH5 q11EdgeS000G021082F00LogH6_exact hBridge32
theorem q11EdgeS000G021082F00LogH4_exact : hsum (q11EdgeS000G021082F00LogY ^ 2) 4 2 = q11EdgeS000G021082F00LogH4 := by
  have hBridge1 : q11EdgeS000G021082F00LogY = N3.frac (30548980185) (1130060607961) := rfl
  have hInt2 : (1130060607961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1130060607961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1277036977665184936577521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30548980185 : Int) * (30548980185 : Int) * (1277036977665184936577521 : Int) = (933240190343522634225 : Int) * 1130060607961 * 1130060607961 := rfl
  have hBridge6 : (q11EdgeS000G021082F00LogY * q11EdgeS000G021082F00LogY) = N3.frac (933240190343522634225) (1277036977665184936577521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F00LogY ^ 2) = (q11EdgeS000G021082F00LogY * q11EdgeS000G021082F00LogY) := pow_two q11EdgeS000G021082F00LogY
  have hBridge8 : (q11EdgeS000G021082F00LogY ^ 2) = N3.frac (933240190343522634225) (1277036977665184936577521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082F00LogH4 = N3.frac (14055805916030126006060756) (126426660788853308721174579) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1277036977665184936577521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14047406754317034302352731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (933240190343522634225 : Int) * (1 : Int) * (14047406754317034302352731 : Int) = (933240190343522634225 : Int) * 1277036977665184936577521 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G021082F00LogY ^ 2) * q11EdgeS000G021082F00LogH5) = N3.frac (933240190343522634225) (14047406754317034302352731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14047406754317034302352731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (126426660788853308721174579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14047406754317034302352731 + (933240190343522634225 : Int) * 9) * (126426660788853308721174579 : Int) = (14055805916030126006060756 : Int) * 9 * 14047406754317034302352731 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G021082F00LogY ^ 2) * q11EdgeS000G021082F00LogH5)) = N3.frac (14055805916030126006060756) (126426660788853308721174579) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (126426660788853308721174579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (126426660788853308721174579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14055805916030126006060756 : Int) * 126426660788853308721174579 = (14055805916030126006060756 : Int) * 126426660788853308721174579 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G021082F00LogY ^ 2) * q11EdgeS000G021082F00LogH5)) = q11EdgeS000G021082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082F00LogY ^ 2) 4 1 q11EdgeS000G021082F00LogH5 q11EdgeS000G021082F00LogH4 q11EdgeS000G021082F00LogH5_exact hBridge32
theorem q11EdgeS000G021082F00LogH3_exact : hsum (q11EdgeS000G021082F00LogY ^ 2) 3 3 = q11EdgeS000G021082F00LogH3 := by
  have hBridge1 : q11EdgeS000G021082F00LogY = N3.frac (30548980185) (1130060607961) := rfl
  have hInt2 : (1130060607961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1130060607961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1277036977665184936577521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30548980185 : Int) * (30548980185 : Int) * (1277036977665184936577521 : Int) = (933240190343522634225 : Int) * 1130060607961 * 1130060607961 := rfl
  have hBridge6 : (q11EdgeS000G021082F00LogY * q11EdgeS000G021082F00LogY) = N3.frac (933240190343522634225) (1277036977665184936577521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F00LogY ^ 2) = (q11EdgeS000G021082F00LogY * q11EdgeS000G021082F00LogY) := pow_two q11EdgeS000G021082F00LogY
  have hBridge8 : (q11EdgeS000G021082F00LogY ^ 2) = N3.frac (933240190343522634225) (1277036977665184936577521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082F00LogH3 = N3.frac (17949260321224258663164002235530788783046556984151) (125573405058965713892215965163500946908924872918957) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082F00LogH4 = N3.frac (14055805916030126006060756) (126426660788853308721174579) := rfl
  have hInt19 : (1277036977665184936577521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (126426660788853308721174579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17939057865566530556030852166214420986989267559851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (933240190343522634225 : Int) * (14055805916030126006060756 : Int) * (17939057865566530556030852166214420986989267559851 : Int) = (1457493665389729590450009902338256579612774900 : Int) * 1277036977665184936577521 * 126426660788853308721174579 := rfl
  have hBridge23 : ((q11EdgeS000G021082F00LogY ^ 2) * q11EdgeS000G021082F00LogH4) = N3.frac (1457493665389729590450009902338256579612774900) (17939057865566530556030852166214420986989267559851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17939057865566530556030852166214420986989267559851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (125573405058965713892215965163500946908924872918957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17939057865566530556030852166214420986989267559851 + (1457493665389729590450009902338256579612774900 : Int) * 7) * (125573405058965713892215965163500946908924872918957 : Int) = (17949260321224258663164002235530788783046556984151 : Int) * 7 * 17939057865566530556030852166214420986989267559851 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G021082F00LogY ^ 2) * q11EdgeS000G021082F00LogH4)) = N3.frac (17949260321224258663164002235530788783046556984151) (125573405058965713892215965163500946908924872918957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (125573405058965713892215965163500946908924872918957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (125573405058965713892215965163500946908924872918957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17949260321224258663164002235530788783046556984151 : Int) * 125573405058965713892215965163500946908924872918957 = (17949260321224258663164002235530788783046556984151 : Int) * 125573405058965713892215965163500946908924872918957 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G021082F00LogY ^ 2) * q11EdgeS000G021082F00LogH4)) = q11EdgeS000G021082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082F00LogY ^ 2) 3 2 q11EdgeS000G021082F00LogH4 q11EdgeS000G021082F00LogH3 q11EdgeS000G021082F00LogH4_exact hBridge32
theorem q11EdgeS000G021082F00LogH2_exact : hsum (q11EdgeS000G021082F00LogY ^ 2) 2 4 = q11EdgeS000G021082F00LogH2 := by
  have hBridge1 : q11EdgeS000G021082F00LogY = N3.frac (30548980185) (1130060607961) := rfl
  have hInt2 : (1130060607961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1130060607961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1277036977665184936577521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30548980185 : Int) * (30548980185 : Int) * (1277036977665184936577521 : Int) = (933240190343522634225 : Int) * 1130060607961 * 1130060607961 := rfl
  have hBridge6 : (q11EdgeS000G021082F00LogY * q11EdgeS000G021082F00LogY) = N3.frac (933240190343522634225) (1277036977665184936577521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F00LogY ^ 2) = (q11EdgeS000G021082F00LogY * q11EdgeS000G021082F00LogY) := pow_two q11EdgeS000G021082F00LogY
  have hBridge8 : (q11EdgeS000G021082F00LogY ^ 2) = N3.frac (933240190343522634225) (1277036977665184936577521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082F00LogH2 = N3.frac (160445636527221143322410630800483435980898395170639728761706257380256805472) (801809408358138097477669215340907428577094886776384165270913733823904827985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082F00LogH3 = N3.frac (17949260321224258663164002235530788783046556984151) (125573405058965713892215965163500946908924872918957) := rfl
  have hInt19 : (1277036977665184936577521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (125573405058965713892215965163500946908924872918957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (160361881671627619495533843068181485715418977355276833054182746764780965597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (933240190343522634225 : Int) * (17949260321224258663164002235530788783046556984151 : Int) * (160361881671627619495533843068181485715418977355276833054182746764780965597 : Int) = (16750971118704765375357546460390053095883563072579141504702123095167975 : Int) * 1277036977665184936577521 * 125573405058965713892215965163500946908924872918957 := rfl
  have hBridge23 : ((q11EdgeS000G021082F00LogY ^ 2) * q11EdgeS000G021082F00LogH3) = N3.frac (16750971118704765375357546460390053095883563072579141504702123095167975) (160361881671627619495533843068181485715418977355276833054182746764780965597) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (160361881671627619495533843068181485715418977355276833054182746764780965597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (801809408358138097477669215340907428577094886776384165270913733823904827985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 160361881671627619495533843068181485715418977355276833054182746764780965597 + (16750971118704765375357546460390053095883563072579141504702123095167975 : Int) * 5) * (801809408358138097477669215340907428577094886776384165270913733823904827985 : Int) = (160445636527221143322410630800483435980898395170639728761706257380256805472 : Int) * 5 * 160361881671627619495533843068181485715418977355276833054182746764780965597 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G021082F00LogY ^ 2) * q11EdgeS000G021082F00LogH3)) = N3.frac (160445636527221143322410630800483435980898395170639728761706257380256805472) (801809408358138097477669215340907428577094886776384165270913733823904827985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (801809408358138097477669215340907428577094886776384165270913733823904827985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (801809408358138097477669215340907428577094886776384165270913733823904827985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (160445636527221143322410630800483435980898395170639728761706257380256805472 : Int) * 801809408358138097477669215340907428577094886776384165270913733823904827985 = (160445636527221143322410630800483435980898395170639728761706257380256805472 : Int) * 801809408358138097477669215340907428577094886776384165270913733823904827985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G021082F00LogY ^ 2) * q11EdgeS000G021082F00LogH3)) = q11EdgeS000G021082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082F00LogY ^ 2) 2 3 q11EdgeS000G021082F00LogH3 q11EdgeS000G021082F00LogH2 q11EdgeS000G021082F00LogH3_exact hBridge32
theorem q11EdgeS000G021082F00LogH1_exact : hsum (q11EdgeS000G021082F00LogY ^ 2) 1 5 = q11EdgeS000G021082F00LogH1 := by
  have hBridge1 : q11EdgeS000G021082F00LogY = N3.frac (30548980185) (1130060607961) := rfl
  have hInt2 : (1130060607961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1130060607961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1277036977665184936577521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30548980185 : Int) * (30548980185 : Int) * (1277036977665184936577521 : Int) = (933240190343522634225 : Int) * 1130060607961 * 1130060607961 := rfl
  have hBridge6 : (q11EdgeS000G021082F00LogY * q11EdgeS000G021082F00LogY) = N3.frac (933240190343522634225) (1277036977665184936577521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F00LogY ^ 2) = (q11EdgeS000G021082F00LogY * q11EdgeS000G021082F00LogY) := pow_two q11EdgeS000G021082F00LogY
  have hBridge8 : (q11EdgeS000G021082F00LogY ^ 2) = N3.frac (933240190343522634225) (1277036977665184936577521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082F00LogH1 = N3.frac (204877893292460820864081926277683671800563714391796136518586294646897121570990636409003349725232557) (614364158107912049878429047923495926593629636774367925076270894438035443643360764054005144473635111) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082F00LogH2 = N3.frac (160445636527221143322410630800483435980898395170639728761706257380256805472) (801809408358138097477669215340907428577094886776384165270913733823904827985) := rfl
  have hInt19 : (1277036977665184936577521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (801809408358138097477669215340907428577094886776384165270913733823904827985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (204788052702637349959476349307831975531209878924789308358756964812678481214453588018001714824545037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (933240190343522634225 : Int) * (160445636527221143322410630800483435980898395170639728761706257380256805472 : Int) * (204788052702637349959476349307831975531209878924789308358756964812678481214453588018001714824545037 : Int) = (29946863274490301535192323283898756451278489002276053276443278072880118845682797000544966895840 : Int) * 1277036977665184936577521 * 801809408358138097477669215340907428577094886776384165270913733823904827985 := rfl
  have hBridge23 : ((q11EdgeS000G021082F00LogY ^ 2) * q11EdgeS000G021082F00LogH2) = N3.frac (29946863274490301535192323283898756451278489002276053276443278072880118845682797000544966895840) (204788052702637349959476349307831975531209878924789308358756964812678481214453588018001714824545037) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (204788052702637349959476349307831975531209878924789308358756964812678481214453588018001714824545037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (614364158107912049878429047923495926593629636774367925076270894438035443643360764054005144473635111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 204788052702637349959476349307831975531209878924789308358756964812678481214453588018001714824545037 + (29946863274490301535192323283898756451278489002276053276443278072880118845682797000544966895840 : Int) * 3) * (614364158107912049878429047923495926593629636774367925076270894438035443643360764054005144473635111 : Int) = (204877893292460820864081926277683671800563714391796136518586294646897121570990636409003349725232557 : Int) * 3 * 204788052702637349959476349307831975531209878924789308358756964812678481214453588018001714824545037 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G021082F00LogY ^ 2) * q11EdgeS000G021082F00LogH2)) = N3.frac (204877893292460820864081926277683671800563714391796136518586294646897121570990636409003349725232557) (614364158107912049878429047923495926593629636774367925076270894438035443643360764054005144473635111) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (614364158107912049878429047923495926593629636774367925076270894438035443643360764054005144473635111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (614364158107912049878429047923495926593629636774367925076270894438035443643360764054005144473635111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (204877893292460820864081926277683671800563714391796136518586294646897121570990636409003349725232557 : Int) * 614364158107912049878429047923495926593629636774367925076270894438035443643360764054005144473635111 = (204877893292460820864081926277683671800563714391796136518586294646897121570990636409003349725232557 : Int) * 614364158107912049878429047923495926593629636774367925076270894438035443643360764054005144473635111 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G021082F00LogY ^ 2) * q11EdgeS000G021082F00LogH2)) = q11EdgeS000G021082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082F00LogY ^ 2) 1 4 q11EdgeS000G021082F00LogH2 q11EdgeS000G021082F00LogH1 q11EdgeS000G021082F00LogH2_exact hBridge32
theorem q11EdgeS000G021082F00LogH0_exact : hsum (q11EdgeS000G021082F00LogY ^ 2) 0 6 = q11EdgeS000G021082F00LogH0 := by
  have hBridge1 : q11EdgeS000G021082F00LogY = N3.frac (30548980185) (1130060607961) := rfl
  have hInt2 : (1130060607961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1130060607961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1277036977665184936577521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30548980185 : Int) * (30548980185 : Int) * (1277036977665184936577521 : Int) = (933240190343522634225 : Int) * 1130060607961 * 1130060607961 := rfl
  have hBridge6 : (q11EdgeS000G021082F00LogY * q11EdgeS000G021082F00LogY) = N3.frac (933240190343522634225) (1277036977665184936577521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F00LogY ^ 2) = (q11EdgeS000G021082F00LogY * q11EdgeS000G021082F00LogY) := pow_two q11EdgeS000G021082F00LogY
  have hBridge8 : (q11EdgeS000G021082F00LogY ^ 2) = N3.frac (933240190343522634225) (1277036977665184936577521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082F00LogH0 = N3.frac (261585649313359087853588285398810420372315556561303556883265975124270131333275716845253798176387115081530534562459163801052) (261521915885314609168378603271953491450104830605738788364301411202705561754190567340108732850530367580032759013148706313277) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082F00LogH1 = N3.frac (204877893292460820864081926277683671800563714391796136518586294646897121570990636409003349725232557) (614364158107912049878429047923495926593629636774367925076270894438035443643360764054005144473635111) := rfl
  have hInt19 : (1277036977665184936577521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (614364158107912049878429047923495926593629636774367925076270894438035443643360764054005144473635111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (261521915885314609168378603271953491450104830605738788364301411202705561754190567340108732850530367580032759013148706313277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (933240190343522634225 : Int) * (204877893292460820864081926277683671800563714391796136518586294646897121570990636409003349725232557 : Int) * (261521915885314609168378603271953491450104830605738788364301411202705561754190567340108732850530367580032759013148706313277 : Int) = (63733428044478685209682126856928922210725955564768518964563921564569579085149505145065325856747501497775549310457487775 : Int) * 1277036977665184936577521 * 614364158107912049878429047923495926593629636774367925076270894438035443643360764054005144473635111 := rfl
  have hBridge23 : ((q11EdgeS000G021082F00LogY ^ 2) * q11EdgeS000G021082F00LogH1) = N3.frac (63733428044478685209682126856928922210725955564768518964563921564569579085149505145065325856747501497775549310457487775) (261521915885314609168378603271953491450104830605738788364301411202705561754190567340108732850530367580032759013148706313277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (261521915885314609168378603271953491450104830605738788364301411202705561754190567340108732850530367580032759013148706313277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (261521915885314609168378603271953491450104830605738788364301411202705561754190567340108732850530367580032759013148706313277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 261521915885314609168378603271953491450104830605738788364301411202705561754190567340108732850530367580032759013148706313277 + (63733428044478685209682126856928922210725955564768518964563921564569579085149505145065325856747501497775549310457487775 : Int) * 1) * (261521915885314609168378603271953491450104830605738788364301411202705561754190567340108732850530367580032759013148706313277 : Int) = (261585649313359087853588285398810420372315556561303556883265975124270131333275716845253798176387115081530534562459163801052 : Int) * 1 * 261521915885314609168378603271953491450104830605738788364301411202705561754190567340108732850530367580032759013148706313277 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G021082F00LogY ^ 2) * q11EdgeS000G021082F00LogH1)) = N3.frac (261585649313359087853588285398810420372315556561303556883265975124270131333275716845253798176387115081530534562459163801052) (261521915885314609168378603271953491450104830605738788364301411202705561754190567340108732850530367580032759013148706313277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (261521915885314609168378603271953491450104830605738788364301411202705561754190567340108732850530367580032759013148706313277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (261521915885314609168378603271953491450104830605738788364301411202705561754190567340108732850530367580032759013148706313277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (261585649313359087853588285398810420372315556561303556883265975124270131333275716845253798176387115081530534562459163801052 : Int) * 261521915885314609168378603271953491450104830605738788364301411202705561754190567340108732850530367580032759013148706313277 = (261585649313359087853588285398810420372315556561303556883265975124270131333275716845253798176387115081530534562459163801052 : Int) * 261521915885314609168378603271953491450104830605738788364301411202705561754190567340108732850530367580032759013148706313277 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G021082F00LogY ^ 2) * q11EdgeS000G021082F00LogH1)) = q11EdgeS000G021082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082F00LogY ^ 2) 0 5 q11EdgeS000G021082F00LogH1 q11EdgeS000G021082F00LogH0 q11EdgeS000G021082F00LogH1_exact hBridge32
theorem q11EdgeS000G021082F00LogP0_exact : (q11EdgeS000G021082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G021082F00LogP0 := by
  have hBridge1 : q11EdgeS000G021082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G021082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G021082F00LogP1_exact : (q11EdgeS000G021082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G021082F00LogP1 := by
  have hBridge1 : q11EdgeS000G021082F00LogP1 = N3.frac (933240190343522634225) (1277036977665184936577521) := rfl
  have hBridge2 : q11EdgeS000G021082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G021082F00LogY = N3.frac (30548980185) (1130060607961) := rfl
  have hInt4 : (1130060607961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1130060607961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1277036977665184936577521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30548980185 : Int) * (30548980185 : Int) * (1277036977665184936577521 : Int) = (933240190343522634225 : Int) * 1130060607961 * 1130060607961 := rfl
  have hBridge8 : (q11EdgeS000G021082F00LogY * q11EdgeS000G021082F00LogY) = N3.frac (933240190343522634225) (1277036977665184936577521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082F00LogY ^ 2) = (q11EdgeS000G021082F00LogY * q11EdgeS000G021082F00LogY) := pow_two q11EdgeS000G021082F00LogY
  have hBridge10 : (q11EdgeS000G021082F00LogY ^ 2) = N3.frac (933240190343522634225) (1277036977665184936577521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1277036977665184936577521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1277036977665184936577521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (933240190343522634225 : Int) * (1277036977665184936577521 : Int) = (933240190343522634225 : Int) * 1 * 1277036977665184936577521 := rfl
  have hBridge15 : (q11EdgeS000G021082F00LogP0 * (q11EdgeS000G021082F00LogY ^ 2)) = N3.frac (933240190343522634225) (1277036977665184936577521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1277036977665184936577521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1277036977665184936577521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (933240190343522634225 : Int) * 1277036977665184936577521 = (933240190343522634225 : Int) * 1277036977665184936577521 := rfl
  have hBridge19 : (q11EdgeS000G021082F00LogP0 * (q11EdgeS000G021082F00LogY ^ 2)) = q11EdgeS000G021082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082F00LogY ^ 2) 0 q11EdgeS000G021082F00LogP0 q11EdgeS000G021082F00LogP1 q11EdgeS000G021082F00LogP0_exact hBridge19
theorem q11EdgeS000G021082F00LogP2_exact : (q11EdgeS000G021082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G021082F00LogP2 := by
  have hBridge1 : q11EdgeS000G021082F00LogP2 = N3.frac (870937252872414356984886805724883141350625) (1630823442324230050548259287837674635180842505441) := rfl
  have hBridge2 : q11EdgeS000G021082F00LogP1 = N3.frac (933240190343522634225) (1277036977665184936577521) := rfl
  have hBridge3 : q11EdgeS000G021082F00LogY = N3.frac (30548980185) (1130060607961) := rfl
  have hInt4 : (1130060607961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1130060607961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1277036977665184936577521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30548980185 : Int) * (30548980185 : Int) * (1277036977665184936577521 : Int) = (933240190343522634225 : Int) * 1130060607961 * 1130060607961 := rfl
  have hBridge8 : (q11EdgeS000G021082F00LogY * q11EdgeS000G021082F00LogY) = N3.frac (933240190343522634225) (1277036977665184936577521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082F00LogY ^ 2) = (q11EdgeS000G021082F00LogY * q11EdgeS000G021082F00LogY) := pow_two q11EdgeS000G021082F00LogY
  have hBridge10 : (q11EdgeS000G021082F00LogY ^ 2) = N3.frac (933240190343522634225) (1277036977665184936577521) := hBridge9.trans hBridge8
  have hInt11 : (1277036977665184936577521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1277036977665184936577521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1630823442324230050548259287837674635180842505441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (933240190343522634225 : Int) * (933240190343522634225 : Int) * (1630823442324230050548259287837674635180842505441 : Int) = (870937252872414356984886805724883141350625 : Int) * 1277036977665184936577521 * 1277036977665184936577521 := rfl
  have hBridge15 : (q11EdgeS000G021082F00LogP1 * (q11EdgeS000G021082F00LogY ^ 2)) = N3.frac (870937252872414356984886805724883141350625) (1630823442324230050548259287837674635180842505441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1630823442324230050548259287837674635180842505441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1630823442324230050548259287837674635180842505441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (870937252872414356984886805724883141350625 : Int) * 1630823442324230050548259287837674635180842505441 = (870937252872414356984886805724883141350625 : Int) * 1630823442324230050548259287837674635180842505441 := rfl
  have hBridge19 : (q11EdgeS000G021082F00LogP1 * (q11EdgeS000G021082F00LogY ^ 2)) = q11EdgeS000G021082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082F00LogY ^ 2) 1 q11EdgeS000G021082F00LogP1 q11EdgeS000G021082F00LogP2 q11EdgeS000G021082F00LogP1_exact hBridge19
theorem q11EdgeS000G021082F00LogP3_exact : (q11EdgeS000G021082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G021082F00LogP3 := by
  have hBridge1 : q11EdgeS000G021082F00LogP3 = N3.frac (812793647647916679622720317450340874577911798965809724350140625) (2082621839891267785656283676210149165135311394224374455249126581360791761) := rfl
  have hBridge2 : q11EdgeS000G021082F00LogP2 = N3.frac (870937252872414356984886805724883141350625) (1630823442324230050548259287837674635180842505441) := rfl
  have hBridge3 : q11EdgeS000G021082F00LogY = N3.frac (30548980185) (1130060607961) := rfl
  have hInt4 : (1130060607961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1130060607961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1277036977665184936577521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30548980185 : Int) * (30548980185 : Int) * (1277036977665184936577521 : Int) = (933240190343522634225 : Int) * 1130060607961 * 1130060607961 := rfl
  have hBridge8 : (q11EdgeS000G021082F00LogY * q11EdgeS000G021082F00LogY) = N3.frac (933240190343522634225) (1277036977665184936577521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082F00LogY ^ 2) = (q11EdgeS000G021082F00LogY * q11EdgeS000G021082F00LogY) := pow_two q11EdgeS000G021082F00LogY
  have hBridge10 : (q11EdgeS000G021082F00LogY ^ 2) = N3.frac (933240190343522634225) (1277036977665184936577521) := hBridge9.trans hBridge8
  have hInt11 : (1630823442324230050548259287837674635180842505441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1277036977665184936577521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2082621839891267785656283676210149165135311394224374455249126581360791761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (870937252872414356984886805724883141350625 : Int) * (933240190343522634225 : Int) * (2082621839891267785656283676210149165135311394224374455249126581360791761 : Int) = (812793647647916679622720317450340874577911798965809724350140625 : Int) * 1630823442324230050548259287837674635180842505441 * 1277036977665184936577521 := rfl
  have hBridge15 : (q11EdgeS000G021082F00LogP2 * (q11EdgeS000G021082F00LogY ^ 2)) = N3.frac (812793647647916679622720317450340874577911798965809724350140625) (2082621839891267785656283676210149165135311394224374455249126581360791761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2082621839891267785656283676210149165135311394224374455249126581360791761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2082621839891267785656283676210149165135311394224374455249126581360791761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (812793647647916679622720317450340874577911798965809724350140625 : Int) * 2082621839891267785656283676210149165135311394224374455249126581360791761 = (812793647647916679622720317450340874577911798965809724350140625 : Int) * 2082621839891267785656283676210149165135311394224374455249126581360791761 := rfl
  have hBridge19 : (q11EdgeS000G021082F00LogP2 * (q11EdgeS000G021082F00LogY ^ 2)) = q11EdgeS000G021082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082F00LogY ^ 2) 2 q11EdgeS000G021082F00LogP2 q11EdgeS000G021082F00LogP3 q11EdgeS000G021082F00LogP2_exact hBridge19
theorem q11EdgeS000G021082F00LogP4_exact : (q11EdgeS000G021082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G021082F00LogP4 := by
  have hBridge1 : q11EdgeS000G021082F00LogP4 = N3.frac (758531698440947830116635450491528695966825909929288666836816450620600183749187890625) (2659585100034251298175017523478337344561167258763497511152687854710110145642254389844178114604481) := rfl
  have hBridge2 : q11EdgeS000G021082F00LogP3 = N3.frac (812793647647916679622720317450340874577911798965809724350140625) (2082621839891267785656283676210149165135311394224374455249126581360791761) := rfl
  have hBridge3 : q11EdgeS000G021082F00LogY = N3.frac (30548980185) (1130060607961) := rfl
  have hInt4 : (1130060607961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1130060607961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1277036977665184936577521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30548980185 : Int) * (30548980185 : Int) * (1277036977665184936577521 : Int) = (933240190343522634225 : Int) * 1130060607961 * 1130060607961 := rfl
  have hBridge8 : (q11EdgeS000G021082F00LogY * q11EdgeS000G021082F00LogY) = N3.frac (933240190343522634225) (1277036977665184936577521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082F00LogY ^ 2) = (q11EdgeS000G021082F00LogY * q11EdgeS000G021082F00LogY) := pow_two q11EdgeS000G021082F00LogY
  have hBridge10 : (q11EdgeS000G021082F00LogY ^ 2) = N3.frac (933240190343522634225) (1277036977665184936577521) := hBridge9.trans hBridge8
  have hInt11 : (2082621839891267785656283676210149165135311394224374455249126581360791761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1277036977665184936577521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2659585100034251298175017523478337344561167258763497511152687854710110145642254389844178114604481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (812793647647916679622720317450340874577911798965809724350140625 : Int) * (933240190343522634225 : Int) * (2659585100034251298175017523478337344561167258763497511152687854710110145642254389844178114604481 : Int) = (758531698440947830116635450491528695966825909929288666836816450620600183749187890625 : Int) * 2082621839891267785656283676210149165135311394224374455249126581360791761 * 1277036977665184936577521 := rfl
  have hBridge15 : (q11EdgeS000G021082F00LogP3 * (q11EdgeS000G021082F00LogY ^ 2)) = N3.frac (758531698440947830116635450491528695966825909929288666836816450620600183749187890625) (2659585100034251298175017523478337344561167258763497511152687854710110145642254389844178114604481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2659585100034251298175017523478337344561167258763497511152687854710110145642254389844178114604481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2659585100034251298175017523478337344561167258763497511152687854710110145642254389844178114604481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (758531698440947830116635450491528695966825909929288666836816450620600183749187890625 : Int) * 2659585100034251298175017523478337344561167258763497511152687854710110145642254389844178114604481 = (758531698440947830116635450491528695966825909929288666836816450620600183749187890625 : Int) * 2659585100034251298175017523478337344561167258763497511152687854710110145642254389844178114604481 := rfl
  have hBridge19 : (q11EdgeS000G021082F00LogP3 * (q11EdgeS000G021082F00LogY ^ 2)) = q11EdgeS000G021082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082F00LogY ^ 2) 3 q11EdgeS000G021082F00LogP3 q11EdgeS000G021082F00LogP4 q11EdgeS000G021082F00LogP3_exact hBridge19
theorem q11EdgeS000G021082F00LogP5_exact : (q11EdgeS000G021082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G021082F00LogP5 := by
  have hBridge1 : q11EdgeS000G021082F00LogP5 = N3.frac (707892266634625663949734314184914232561402354565035411794529109684516118726130230564614279641971181640625) (3396388517991098820368553289246149239611751046827776472263654690944228074729747627793619907149745033506918948222710471601) := rfl
  have hBridge2 : q11EdgeS000G021082F00LogP4 = N3.frac (758531698440947830116635450491528695966825909929288666836816450620600183749187890625) (2659585100034251298175017523478337344561167258763497511152687854710110145642254389844178114604481) := rfl
  have hBridge3 : q11EdgeS000G021082F00LogY = N3.frac (30548980185) (1130060607961) := rfl
  have hInt4 : (1130060607961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1130060607961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1277036977665184936577521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30548980185 : Int) * (30548980185 : Int) * (1277036977665184936577521 : Int) = (933240190343522634225 : Int) * 1130060607961 * 1130060607961 := rfl
  have hBridge8 : (q11EdgeS000G021082F00LogY * q11EdgeS000G021082F00LogY) = N3.frac (933240190343522634225) (1277036977665184936577521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082F00LogY ^ 2) = (q11EdgeS000G021082F00LogY * q11EdgeS000G021082F00LogY) := pow_two q11EdgeS000G021082F00LogY
  have hBridge10 : (q11EdgeS000G021082F00LogY ^ 2) = N3.frac (933240190343522634225) (1277036977665184936577521) := hBridge9.trans hBridge8
  have hInt11 : (2659585100034251298175017523478337344561167258763497511152687854710110145642254389844178114604481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1277036977665184936577521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3396388517991098820368553289246149239611751046827776472263654690944228074729747627793619907149745033506918948222710471601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (758531698440947830116635450491528695966825909929288666836816450620600183749187890625 : Int) * (933240190343522634225 : Int) * (3396388517991098820368553289246149239611751046827776472263654690944228074729747627793619907149745033506918948222710471601 : Int) = (707892266634625663949734314184914232561402354565035411794529109684516118726130230564614279641971181640625 : Int) * 2659585100034251298175017523478337344561167258763497511152687854710110145642254389844178114604481 * 1277036977665184936577521 := rfl
  have hBridge15 : (q11EdgeS000G021082F00LogP4 * (q11EdgeS000G021082F00LogY ^ 2)) = N3.frac (707892266634625663949734314184914232561402354565035411794529109684516118726130230564614279641971181640625) (3396388517991098820368553289246149239611751046827776472263654690944228074729747627793619907149745033506918948222710471601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3396388517991098820368553289246149239611751046827776472263654690944228074729747627793619907149745033506918948222710471601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3396388517991098820368553289246149239611751046827776472263654690944228074729747627793619907149745033506918948222710471601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (707892266634625663949734314184914232561402354565035411794529109684516118726130230564614279641971181640625 : Int) * 3396388517991098820368553289246149239611751046827776472263654690944228074729747627793619907149745033506918948222710471601 = (707892266634625663949734314184914232561402354565035411794529109684516118726130230564614279641971181640625 : Int) * 3396388517991098820368553289246149239611751046827776472263654690944228074729747627793619907149745033506918948222710471601 := rfl
  have hBridge19 : (q11EdgeS000G021082F00LogP4 * (q11EdgeS000G021082F00LogY ^ 2)) = q11EdgeS000G021082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082F00LogY ^ 2) 4 q11EdgeS000G021082F00LogP4 q11EdgeS000G021082F00LogP5 q11EdgeS000G021082F00LogP4_exact hBridge19
theorem q11EdgeS000G021082F00LogP6_exact : (q11EdgeS000G021082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G021082F00LogP6 := by
  have hBridge1 : q11EdgeS000G021082F00LogP6 = N3.frac (660633513656805731385158885496251403126982840965908220960153006022572936900305270136137545753749223942482116907473457275390625) (4337313727992089431404252929057578031802495744873845745713187505535315512911421254797797481149580542807167737148995341026245706871968976805481121) := rfl
  have hBridge2 : q11EdgeS000G021082F00LogP5 = N3.frac (707892266634625663949734314184914232561402354565035411794529109684516118726130230564614279641971181640625) (3396388517991098820368553289246149239611751046827776472263654690944228074729747627793619907149745033506918948222710471601) := rfl
  have hBridge3 : q11EdgeS000G021082F00LogY = N3.frac (30548980185) (1130060607961) := rfl
  have hInt4 : (1130060607961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1130060607961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1277036977665184936577521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30548980185 : Int) * (30548980185 : Int) * (1277036977665184936577521 : Int) = (933240190343522634225 : Int) * 1130060607961 * 1130060607961 := rfl
  have hBridge8 : (q11EdgeS000G021082F00LogY * q11EdgeS000G021082F00LogY) = N3.frac (933240190343522634225) (1277036977665184936577521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082F00LogY ^ 2) = (q11EdgeS000G021082F00LogY * q11EdgeS000G021082F00LogY) := pow_two q11EdgeS000G021082F00LogY
  have hBridge10 : (q11EdgeS000G021082F00LogY ^ 2) = N3.frac (933240190343522634225) (1277036977665184936577521) := hBridge9.trans hBridge8
  have hInt11 : (3396388517991098820368553289246149239611751046827776472263654690944228074729747627793619907149745033506918948222710471601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1277036977665184936577521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4337313727992089431404252929057578031802495744873845745713187505535315512911421254797797481149580542807167737148995341026245706871968976805481121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (707892266634625663949734314184914232561402354565035411794529109684516118726130230564614279641971181640625 : Int) * (933240190343522634225 : Int) * (4337313727992089431404252929057578031802495744873845745713187505535315512911421254797797481149580542807167737148995341026245706871968976805481121 : Int) = (660633513656805731385158885496251403126982840965908220960153006022572936900305270136137545753749223942482116907473457275390625 : Int) * 3396388517991098820368553289246149239611751046827776472263654690944228074729747627793619907149745033506918948222710471601 * 1277036977665184936577521 := rfl
  have hBridge15 : (q11EdgeS000G021082F00LogP5 * (q11EdgeS000G021082F00LogY ^ 2)) = N3.frac (660633513656805731385158885496251403126982840965908220960153006022572936900305270136137545753749223942482116907473457275390625) (4337313727992089431404252929057578031802495744873845745713187505535315512911421254797797481149580542807167737148995341026245706871968976805481121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4337313727992089431404252929057578031802495744873845745713187505535315512911421254797797481149580542807167737148995341026245706871968976805481121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4337313727992089431404252929057578031802495744873845745713187505535315512911421254797797481149580542807167737148995341026245706871968976805481121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (660633513656805731385158885496251403126982840965908220960153006022572936900305270136137545753749223942482116907473457275390625 : Int) * 4337313727992089431404252929057578031802495744873845745713187505535315512911421254797797481149580542807167737148995341026245706871968976805481121 = (660633513656805731385158885496251403126982840965908220960153006022572936900305270136137545753749223942482116907473457275390625 : Int) * 4337313727992089431404252929057578031802495744873845745713187505535315512911421254797797481149580542807167737148995341026245706871968976805481121 := rfl
  have hBridge19 : (q11EdgeS000G021082F00LogP5 * (q11EdgeS000G021082F00LogY ^ 2)) = q11EdgeS000G021082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082F00LogY ^ 2) 5 q11EdgeS000G021082F00LogP5 q11EdgeS000G021082F00LogP6 q11EdgeS000G021082F00LogP5_exact hBridge19
def q11EdgeS000G021082F00LogPositive : QI := ⟨((1172915468975 : Rat) / 549755813888), ((73307216811 : Rat) / 34359738368)⟩
theorem q11EdgeS000G021082F00LogPositive_exact : logPos q11EdgeS000G021082F00LogArgument q11EdgeS000G021082F00LogK = q11EdgeS000G021082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G021082F00LogArgument q11EdgeS000G021082F00LogK q11EdgeS000G021082F00LogDown q11EdgeS000G021082F00LogUp q11EdgeS000G021082F00LogY q11EdgeS000G021082F00LogH0 q11EdgeS000G021082F00LogP6 q11EdgeS000G021082F00LogPositive
    q11EdgeS000G021082F00LogDown_exact q11EdgeS000G021082F00LogUp_exact q11EdgeS000G021082F00LogY_exact q11EdgeS000G021082F00LogH0_exact q11EdgeS000G021082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082F00LogDown = N3.frac (580304794073) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G021082F00LogUp = N3.frac (1160609588147) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G021082F00LogY = N3.frac (30548980185) (1130060607961) := rfl
  have hBridge7 : q11EdgeS000G021082F00LogH0 = N3.frac (261585649313359087853588285398810420372315556561303556883265975124270131333275716845253798176387115081530534562459163801052) (261521915885314609168378603271953491450104830605738788364301411202705561754190567340108732850530367580032759013148706313277) := rfl
  have hBridge8 : q11EdgeS000G021082F00LogP6 = N3.frac (660633513656805731385158885496251403126982840965908220960153006022572936900305270136137545753749223942482116907473457275390625) (4337313727992089431404252929057578031802495744873845745713187505535315512911421254797797481149580542807167737148995341026245706871968976805481121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (580304794073 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 580304794072 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G021082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1130060607961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1130060607960 rfl
  have hInt15 : (0 : Int) * 1130060607961 ≤ (30548980185 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30548980185 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G021082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1130060607961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (261521915885314609168378603271953491450104830605738788364301411202705561754190567340108732850530367580032759013148706313277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (295535615260484130788573029030127786368222080371504095074521965492779703324016622167814785304915679728784623974695029449282445546198197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (30548980185 : Int) * (261585649313359087853588285398810420372315556561303556883265975124270131333275716845253798176387115081530534562459163801052 : Int) * (295535615260484130788573029030127786368222080371504095074521965492779703324016622167814785304915679728784623974695029449282445546198197 : Int) = (7991174817554165630628942711796384354525388259958509096996912632156031154687587505047328991786439113514990959821022639830006830154620 : Int) * 1130060607961 * 261521915885314609168378603271953491450104830605738788364301411202705561754190567340108732850530367580032759013148706313277 := rfl
  have hBridge21 : (q11EdgeS000G021082F00LogY * q11EdgeS000G021082F00LogH0) = N3.frac (7991174817554165630628942711796384354525388259958509096996912632156031154687587505047328991786439113514990959821022639830006830154620) (295535615260484130788573029030127786368222080371504095074521965492779703324016622167814785304915679728784623974695029449282445546198197) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (295535615260484130788573029030127786368222080371504095074521965492779703324016622167814785304915679728784623974695029449282445546198197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (295535615260484130788573029030127786368222080371504095074521965492779703324016622167814785304915679728784623974695029449282445546198197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (7991174817554165630628942711796384354525388259958509096996912632156031154687587505047328991786439113514990959821022639830006830154620 : Int) * (295535615260484130788573029030127786368222080371504095074521965492779703324016622167814785304915679728784623974695029449282445546198197 : Int) = (15982349635108331261257885423592768709050776519917018193993825264312062309375175010094657983572878227029981919642045279660013660309240 : Int) * 1 * 295535615260484130788573029030127786368222080371504095074521965492779703324016622167814785304915679728784623974695029449282445546198197 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G021082F00LogY * q11EdgeS000G021082F00LogH0)) = N3.frac (15982349635108331261257885423592768709050776519917018193993825264312062309375175010094657983572878227029981919642045279660013660309240) (295535615260484130788573029030127786368222080371504095074521965492779703324016622167814785304915679728784623974695029449282445546198197) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1130060607961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4337313727992089431404252929057578031802495744873845745713187505535315512911421254797797481149580542807167737148995341026245706871968976805481121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4901427388372331966651372870971821633392926134129253672648778082040427701276635248337376509671649425384804358631098319920475749165103457517933103234367804281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30548980185 : Int) * (660633513656805731385158885496251403126982840965908220960153006022572936900305270136137545753749223942482116907473457275390625 : Int) * (4901427388372331966651372870971821633392926134129253672648778082040427701276635248337376509671649425384804358631098319920475749165103457517933103234367804281 : Int) = (20181680118248685178479651396101668005904645847502536502640315855551766312084681017839938137665815931678013769123260124719352291259765625 : Int) * 1130060607961 * 4337313727992089431404252929057578031802495744873845745713187505535315512911421254797797481149580542807167737148995341026245706871968976805481121 := rfl
  have hBridge31 : (q11EdgeS000G021082F00LogY * q11EdgeS000G021082F00LogP6) = N3.frac (20181680118248685178479651396101668005904645847502536502640315855551766312084681017839938137665815931678013769123260124719352291259765625) (4901427388372331966651372870971821633392926134129253672648778082040427701276635248337376509671649425384804358631098319920475749165103457517933103234367804281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1130060607961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1130060607961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1277036977665184936577521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (30548980185 : Int) * (30548980185 : Int) * (1277036977665184936577521 : Int) = (933240190343522634225 : Int) * 1130060607961 * 1130060607961 := rfl
  have hBridge36 : (q11EdgeS000G021082F00LogY * q11EdgeS000G021082F00LogY) = N3.frac (933240190343522634225) (1277036977665184936577521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G021082F00LogY ^ 2) = (q11EdgeS000G021082F00LogY * q11EdgeS000G021082F00LogY) := pow_two q11EdgeS000G021082F00LogY
  have hBridge38 : (q11EdgeS000G021082F00LogY ^ 2) = N3.frac (933240190343522634225) (1277036977665184936577521) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1277036977665184936577521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1277036977665184936577521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1277036977665184936577521 - (933240190343522634225 : Int) * 1) * (1277036977665184936577521 : Int) = (1276103737474841413943296 : Int) * 1 * 1277036977665184936577521 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G021082F00LogY ^ 2)) = N3.frac (1276103737474841413943296) (1277036977665184936577521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4901427388372331966651372870971821633392926134129253672648778082040427701276635248337376509671649425384804358631098319920475749165103457517933103234367804281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1277036977665184936577521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4897845495984812690251753385756259919048305668177179939568879982084570171312648843948564433556356659385532701941628690413193057332601767701361446694531629056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1276103737474841413943296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (20181680118248685178479651396101668005904645847502536502640315855551766312084681017839938137665815931678013769123260124719352291259765625 : Int) * 1277036977665184936577521 * (4897845495984812690251753385756259919048305668177179939568879982084570171312648843948564433556356659385532701941628690413193057332601767701361446694531629056 : Int) = (20181680118248685178479651396101668005904645847502536502640315855551766312084681017839938137665815931678013769123260124719352291259765625 : Int) * 4901427388372331966651372870971821633392926134129253672648778082040427701276635248337376509671649425384804358631098319920475749165103457517933103234367804281 * (1276103737474841413943296 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G021082F00LogY * q11EdgeS000G021082F00LogP6) / ((1 : Rat) - (q11EdgeS000G021082F00LogY ^ 2))) = N3.frac (20181680118248685178479651396101668005904645847502536502640315855551766312084681017839938137665815931678013769123260124719352291259765625) (4897845495984812690251753385756259919048305668177179939568879982084570171312648843948564433556356659385532701941628690413193057332601767701361446694531629056) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4897845495984812690251753385756259919048305668177179939568879982084570171312648843948564433556356659385532701941628690413193057332601767701361446694531629056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2448922747992406345125876692878129959524152834088589969784439991042285085656324421974282216778178329692766350970814345206596528666300883850680723347265814528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (20181680118248685178479651396101668005904645847502536502640315855551766312084681017839938137665815931678013769123260124719352291259765625 : Int) * (2448922747992406345125876692878129959524152834088589969784439991042285085656324421974282216778178329692766350970814345206596528666300883850680723347265814528 : Int) = (20181680118248685178479651396101668005904645847502536502640315855551766312084681017839938137665815931678013769123260124719352291259765625 : Int) * 1 * 4897845495984812690251753385756259919048305668177179939568879982084570171312648843948564433556356659385532701941628690413193057332601767701361446694531629056 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G021082F00LogY * q11EdgeS000G021082F00LogP6) / ((1 : Rat) - (q11EdgeS000G021082F00LogY ^ 2)))) = N3.frac (20181680118248685178479651396101668005904645847502536502640315855551766312084681017839938137665815931678013769123260124719352291259765625) (2448922747992406345125876692878129959524152834088589969784439991042285085656324421974282216778178329692766350970814345206596528666300883850680723347265814528) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS000G021082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G021082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G021082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G021082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1160609588147 : Int) * 549755813888 - (580304794073 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS000G021082F00LogUp - q11EdgeS000G021082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1160609588146 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (580304794073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1160609588146 : Int) = (1 : Int) * 1099511627776 * (580304794073 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G021082F00LogUp - q11EdgeS000G021082F00LogDown) / q11EdgeS000G021082F00LogDown) = N3.frac (1) (1160609588146) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (295535615260484130788573029030127786368222080371504095074521965492779703324016622167814785304915679728784623974695029449282445546198197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2448922747992406345125876692878129959524152834088589969784439991042285085656324421974282216778178329692766350970814345206596528666300883850680723347265814528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (188567051595415288574692505351616006883359768224821427673401879310255951595536980492019730691919731386343009024752704580907932707305168056502415697739467718656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((15982349635108331261257885423592768709050776519917018193993825264312062309375175010094657983572878227029981919642045279660013660309240 : Int) * 2448922747992406345125876692878129959524152834088589969784439991042285085656324421974282216778178329692766350970814345206596528666300883850680723347265814528 - (20181680118248685178479651396101668005904645847502536502640315855551766312084681017839938137665815931678013769123260124719352291259765625 : Int) * 295535615260484130788573029030127786368222080371504095074521965492779703324016622167814785304915679728784623974695029449282445546198197) * (188567051595415288574692505351616006883359768224821427673401879310255951595536980492019730691919731386343009024752704580907932707305168056502415697739467718656 : Int) = (10197568051495704709044046538560588757830453721869762968990288382156312260933269930054048070806597693802635324284662589175347230310545735302906765708590474395 : Int) * 295535615260484130788573029030127786368222080371504095074521965492779703324016622167814785304915679728784623974695029449282445546198197 * 2448922747992406345125876692878129959524152834088589969784439991042285085656324421974282216778178329692766350970814345206596528666300883850680723347265814528 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G021082F00LogY * q11EdgeS000G021082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G021082F00LogY * q11EdgeS000G021082F00LogP6) / ((1 : Rat) - (q11EdgeS000G021082F00LogY ^ 2))))) = N3.frac (10197568051495704709044046538560588757830453721869762968990288382156312260933269930054048070806597693802635324284662589175347230310545735302906765708590474395) (188567051595415288574692505351616006883359768224821427673401879310255951595536980492019730691919731386343009024752704580907932707305168056502415697739467718656) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G021082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (188567051595415288574692505351616006883359768224821427673401879310255951595536980492019730691919731386343009024752704580907932707305168056502415697739467718656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (89915777013499874389024975467498782579116710770045007549954356818321204946297159429559579225501886075183395874382355013326612809803566005946357582921728000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((10197568051495704709044046538560588757830453721869762968990288382156312260933269930054048070806597693802635324284662589175347230310545735302906765708590474395 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 188567051595415288574692505351616006883359768224821427673401879310255951595536980492019730691919731386343009024752704580907932707305168056502415697739467718656) * (89915777013499874389024975467498782579116710770045007549954356818321204946297159429559579225501886075183395874382355013326612809803566005946357582921728000000000000000000000 : Int) = (191837181344550722826330989204449100052947688388421135185574925779549213044659530565364695885089431995808645943408209033700715614699282989702471517973143022581754669078422103 : Int) * 188567051595415288574692505351616006883359768224821427673401879310255951595536980492019730691919731386343009024752704580907932707305168056502415697739467718656 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G021082F00LogY * q11EdgeS000G021082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G021082F00LogY * q11EdgeS000G021082F00LogP6) / ((1 : Rat) - (q11EdgeS000G021082F00LogY ^ 2))))) + ((q11EdgeS000G021082F00LogK : Rat) * L2.lo)) = N3.frac (191837181344550722826330989204449100052947688388421135185574925779549213044659530565364695885089431995808645943408209033700715614699282989702471517973143022581754669078422103) (89915777013499874389024975467498782579116710770045007549954356818321204946297159429559579225501886075183395874382355013326612809803566005946357582921728000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (295535615260484130788573029030127786368222080371504095074521965492779703324016622167814785304915679728784623974695029449282445546198197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2448922747992406345125876692878129959524152834088589969784439991042285085656324421974282216778178329692766350970814345206596528666300883850680723347265814528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (188567051595415288574692505351616006883359768224821427673401879310255951595536980492019730691919731386343009024752704580907932707305168056502415697739467718656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((15982349635108331261257885423592768709050776519917018193993825264312062309375175010094657983572878227029981919642045279660013660309240 : Int) * 2448922747992406345125876692878129959524152834088589969784439991042285085656324421974282216778178329692766350970814345206596528666300883850680723347265814528 + (20181680118248685178479651396101668005904645847502536502640315855551766312084681017839938137665815931678013769123260124719352291259765625 : Int) * 295535615260484130788573029030127786368222080371504095074521965492779703324016622167814785304915679728784623974695029449282445546198197) * (188567051595415288574692505351616006883359768224821427673401879310255951595536980492019730691919731386343009024752704580907932707305168056502415697739467718656 : Int) = (10197568051495704712152025276770886275316320036869419841899603842671702882339878571809020082867638570549985797485198242653761350755527794509687018562594380645 : Int) * 295535615260484130788573029030127786368222080371504095074521965492779703324016622167814785304915679728784623974695029449282445546198197 * 2448922747992406345125876692878129959524152834088589969784439991042285085656324421974282216778178329692766350970814345206596528666300883850680723347265814528 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G021082F00LogY * q11EdgeS000G021082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G021082F00LogY * q11EdgeS000G021082F00LogP6) / ((1 : Rat) - (q11EdgeS000G021082F00LogY ^ 2))))) = N3.frac (10197568051495704712152025276770886275316320036869419841899603842671702882339878571809020082867638570549985797485198242653761350755527794509687018562594380645) (188567051595415288574692505351616006883359768224821427673401879310255951595536980492019730691919731386343009024752704580907932707305168056502415697739467718656) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (188567051595415288574692505351616006883359768224821427673401879310255951595536980492019730691919731386343009024752704580907932707305168056502415697739467718656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1160609588146 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (188567051595415288574692505351616006883359768224821427673401879310255951595536980492019730691919731386343009024752704580907932707305168056502415697739467718656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((10197568051495704712152025276770886275316320036869419841899603842671702882339878571809020082867638570549985797485198242653761350755527794509687018562594380645 : Int) * 1160609588146 + (1 : Int) * 188567051595415288574692505351616006883359768224821427673401879310255951595536980492019730691919731386343009024752704580907932707305168056502415697739467718656) * (188567051595415288574692505351616006883359768224821427673401879310255951595536980492019730691919731386343009024752704580907932707305168056502415697739467718656 : Int) = (10197568051658177134852443563217466480140903389336925563353772625862121637491895128597402019964746170763729699241708976708029854187006193778528249058487540581 : Int) * 188567051595415288574692505351616006883359768224821427673401879310255951595536980492019730691919731386343009024752704580907932707305168056502415697739467718656 * 1160609588146 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G021082F00LogY * q11EdgeS000G021082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G021082F00LogY * q11EdgeS000G021082F00LogP6) / ((1 : Rat) - (q11EdgeS000G021082F00LogY ^ 2))))) + ((q11EdgeS000G021082F00LogUp - q11EdgeS000G021082F00LogDown) / q11EdgeS000G021082F00LogDown)) = N3.frac (10197568051658177134852443563217466480140903389336925563353772625862121637491895128597402019964746170763729699241708976708029854187006193778528249058487540581) (188567051595415288574692505351616006883359768224821427673401879310255951595536980492019730691919731386343009024752704580907932707305168056502415697739467718656) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G021082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (188567051595415288574692505351616006883359768224821427673401879310255951595536980492019730691919731386343009024752704580907932707305168056502415697739467718656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (89915777013499874389024975467498782579116710770045007549954356818321204946297159429559579225501886075183395874382355013326612809803566005946357582921728000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((10197568051658177134852443563217466480140903389336925563353772625862121637491895128597402019964746170763729699241708976708029854187006193778528249058487540581 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 188567051595415288574692505351616006883359768224821427673401879310255951595536980492019730691919731386343009024752704580907932707305168056502415697739467718656) * (89915777013499874389024975467498782579116710770045007549954356818321204946297159429559579225501886075183395874382355013326612809803566005946357582921728000000000000000000000 : Int) = (191837181344628195716409580636754971820008219615305028491836733959585888335520102825493728880287090257316230308791741358344666864275240560836249747434723571037711722784218537 : Int) * 188567051595415288574692505351616006883359768224821427673401879310255951595536980492019730691919731386343009024752704580907932707305168056502415697739467718656 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G021082F00LogY * q11EdgeS000G021082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G021082F00LogY * q11EdgeS000G021082F00LogP6) / ((1 : Rat) - (q11EdgeS000G021082F00LogY ^ 2))))) + ((q11EdgeS000G021082F00LogUp - q11EdgeS000G021082F00LogDown) / q11EdgeS000G021082F00LogDown)) + ((q11EdgeS000G021082F00LogK : Rat) * L2.hi)) = N3.frac (191837181344628195716409580636754971820008219615305028491836733959585888335520102825493728880287090257316230308791741358344666864275240560836249747434723571037711722784218537) (89915777013499874389024975467498782579116710770045007549954356818321204946297159429559579225501886075183395874382355013326612809803566005946357582921728000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (89915777013499874389024975467498782579116710770045007549954356818321204946297159429559579225501886075183395874382355013326612809803566005946357582921728000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2345830937950 : Int) * 89915777013499874389024975467498782579116710770045007549954356818321204946297159429559579225501886075183395874382355013326612809803566005946357582921728000000000000000000000 ≤ (191837181344550722826330989204449100052947688388421135185574925779549213044659530565364695885089431995808645943408209033700715614699282989702471517973143022581754669078422103 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25205411962943907037704382502326938715789673868974143471131022686968551571727649731466449805310948382698854043288989416084873763953018525556029334944202236704100267147132928 rfl
  have hInt114 : (191837181344550722826330989204449100052947688388421135185574925779549213044659530565364695885089431995808645943408209033700715614699282989702471517973143022581754669078422103 : Int) * 1099511627776 < ((2345830937950 : Int)+1) * 89915777013499874389024975467498782579116710770045007549954356818321204946297159429559579225501886075183395874382355013326612809803566005946357582921728000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64710365050555967351320592965171843863327036901070864078823334131352653374569509698093129420190937692484541831093365597241739045850547480390328247977525763295899732852867071 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G021082F00LogY * q11EdgeS000G021082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G021082F00LogY * q11EdgeS000G021082F00LogP6) / ((1 : Rat) - (q11EdgeS000G021082F00LogY ^ 2))))) + ((q11EdgeS000G021082F00LogK : Rat) * L2.lo))) = N3.frac (2345830937950) 1099511627776 := root129_rdn_cert (2345830937950 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (89915777013499874389024975467498782579116710770045007549954356818321204946297159429559579225501886075183395874382355013326612809803566005946357582921728000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2345830937952 : Int)-1) * 89915777013499874389024975467498782579116710770045007549954356818321204946297159429559579225501886075183395874382355013326612809803566005946357582921728000000000000000000000 < (191837181344628195716409580636754971820008219615305028491836733959585888335520102825493728880287090257316230308791741358344666864275240560836249747434723571037711722784218537 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20471978428267218952555786758274344131060864423160341574373582301913408218774862648496896553387431660011030982890752456408599745361263451903340638570657800713390420983283711 rfl
  have hInt118 : (191837181344628195716409580636754971820008219615305028491836733959585888335520102825493728880287090257316230308791741358344666864275240560836249747434723571037711722784218537 : Int) * 1099511627776 ≤ (2345830937952 : Int) * 89915777013499874389024975467498782579116710770045007549954356818321204946297159429559579225501886075183395874382355013326612809803566005946357582921728000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69443798585232655436469188709224438448055846346884665975580774516407796727522296781062682672114454415172364891491602556918013064442302554043016944351070199286609579016716288 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G021082F00LogY * q11EdgeS000G021082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G021082F00LogY * q11EdgeS000G021082F00LogP6) / ((1 : Rat) - (q11EdgeS000G021082F00LogY ^ 2))))) + ((q11EdgeS000G021082F00LogUp - q11EdgeS000G021082F00LogDown) / q11EdgeS000G021082F00LogDown)) + ((q11EdgeS000G021082F00LogK : Rat) * L2.hi))) = N3.frac (2345830937952) 1099511627776 := root129_rup_cert (2345830937952 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G021082F00LogPositive.lo = N3.frac (1172915468975) (549755813888) := rfl
  have hBridge121 : q11EdgeS000G021082F00LogPositive.hi = N3.frac (73307216811) (34359738368) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2345830937950 : Int) * 549755813888 = (1172915468975 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G021082F00LogY * q11EdgeS000G021082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G021082F00LogY * q11EdgeS000G021082F00LogP6) / ((1 : Rat) - (q11EdgeS000G021082F00LogY ^ 2))))) + ((q11EdgeS000G021082F00LogK : Rat) * L2.lo))) = q11EdgeS000G021082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2345830937952 : Int) * 34359738368 = (73307216811 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G021082F00LogY * q11EdgeS000G021082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G021082F00LogY * q11EdgeS000G021082F00LogP6) / ((1 : Rat) - (q11EdgeS000G021082F00LogY ^ 2))))) + ((q11EdgeS000G021082F00LogUp - q11EdgeS000G021082F00LogDown) / q11EdgeS000G021082F00LogDown)) + ((q11EdgeS000G021082F00LogK : Rat) * L2.hi))) = q11EdgeS000G021082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G021082F00LogValue : QI := ⟨((1172915468975 : Rat) / 549755813888), ((73307216811 : Rat) / 34359738368)⟩
theorem q11EdgeS000G021082F00LogValue_exact : logI q11EdgeS000G021082F00LogArgument = q11EdgeS000G021082F00LogValue := by
  refine q11LogI082_exact q11EdgeS000G021082F00LogArgument q11EdgeS000G021082F00LogK q11EdgeS000G021082F00LogPositive q11EdgeS000G021082F00LogValue q11EdgeS000G021082F00LogK_exact q11EdgeS000G021082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082F00LogArgument = N3.frac (825111354911043202060750708738050319785481) (97709378136278240986551522360162025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97709378136278240986551522360162025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97709378136278240986551522360162024999999 rfl
  have hInt7 : (0 : Int) * 97709378136278240986551522360162025000000 < (825111354911043202060750708738050319785481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 825111354911043202060750708738050319785480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G021082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G021082F00LogPositive.lo = N3.frac (1172915468975) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G021082F00LogPositive.hi = N3.frac (73307216811) (34359738368) := rfl
  have hBridge11 : q11EdgeS000G021082F00LogValue.lo = N3.frac (1172915468975) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G021082F00LogValue.hi = N3.frac (73307216811) (34359738368) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1172915468975 : Int) * 549755813888 = (1172915468975 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G021082F00LogPositive.lo = q11EdgeS000G021082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (73307216811 : Int) * 34359738368 = (73307216811 : Int) * 34359738368 := rfl
  have hBridge20 : q11EdgeS000G021082F00LogPositive.hi = q11EdgeS000G021082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G021082F00AtanMagnitude : Rat := ((908279730712246450941 : Rat) / 11801935787500000000)
def q11EdgeS000G021082F00AtanReduced : Rat := ((11801935787500000000 : Rat) / 908279730712246450941)
def q11EdgeS000G021082F00AtanRatio : Rat := ((11801935787500000000 : Rat) / 908279730712246450941)
def q11EdgeS000G021082F00AtanDown : Rat := ((3571687551 : Rat) / 274877906944)
def q11EdgeS000G021082F00AtanUp : Rat := ((14286750205 : Rat) / 1099511627776)
def q11EdgeS000G021082F00AtanIndex : Nat := 0
theorem q11EdgeS000G021082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G021082F00AtanArgument = q11EdgeS000G021082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G021082F00AtanArgument = N3.frac (908279730712246450941) (11801935787500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11801935787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11801935787499999999 rfl
  have hInt5 : (0 : Int) * 11801935787500000000 ≤ (908279730712246450941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 908279730712246450941 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G021082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G021082F00AtanMagnitude = N3.frac (908279730712246450941) (11801935787500000000) := rfl
  have hInt8 : (11801935787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11801935787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (908279730712246450941 : Int) * 11801935787500000000 = (908279730712246450941 : Int) * 11801935787500000000 := rfl
  have hBridge11 : q11EdgeS000G021082F00AtanArgument = q11EdgeS000G021082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G021082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G021082F00AtanMagnitude = q11EdgeS000G021082F00AtanReduced := by
  have hBridge1 : q11EdgeS000G021082F00AtanMagnitude = N3.frac (908279730712246450941) (11801935787500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11801935787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11801935787499999999 rfl
  have hInt5 : (1 : Int) * 11801935787500000000 < (908279730712246450941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 896477794924746450940 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G021082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (11801935787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (908279730712246450941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (908279730712246450941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 11801935787500000000 * (908279730712246450941 : Int) = (11801935787500000000 : Int) * 1 * (908279730712246450941 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G021082F00AtanMagnitude) = N3.frac (11801935787500000000) (908279730712246450941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G021082F00AtanReduced = N3.frac (11801935787500000000) (908279730712246450941) := rfl
  have hInt14 : (908279730712246450941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (908279730712246450941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11801935787500000000 : Int) * 908279730712246450941 = (11801935787500000000 : Int) * 908279730712246450941 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G021082F00AtanMagnitude) = q11EdgeS000G021082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G021082F00AtanIndex_exact : atIdx q11EdgeS000G021082F00AtanReduced = q11EdgeS000G021082F00AtanIndex := by
  have hBridge1 : q11EdgeS000G021082F00AtanReduced = N3.frac (11801935787500000000) (908279730712246450941) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (908279730712246450941 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 908279730712246450940 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (11801935787500000000 : Int) * 8 < (1 : Int) * 908279730712246450941 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 813864244412246450940 rfl
  have hBridge13 : q11EdgeS000G021082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G021082F00AtanIndex]
theorem q11EdgeS000G021082F00AtanRatio_exact : (q11EdgeS000G021082F00AtanReduced - (q11EdgeS000G021082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G021082F00AtanReduced * ((q11EdgeS000G021082F00AtanIndex : Rat) / 4)) = q11EdgeS000G021082F00AtanRatio := by
  have hBridge1 : q11EdgeS000G021082F00AtanReduced = N3.frac (11801935787500000000) (908279730712246450941) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G021082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G021082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G021082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G021082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (908279730712246450941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (908279730712246450941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((11801935787500000000 : Int) * 1 - (0 : Int) * 908279730712246450941) * (908279730712246450941 : Int) = (11801935787500000000 : Int) * 908279730712246450941 * 1 := rfl
  have hBridge16 : (q11EdgeS000G021082F00AtanReduced - ((q11EdgeS000G021082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (11801935787500000000) (908279730712246450941) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (908279730712246450941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11801935787500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 908279730712246450941 * 1 := rfl
  have hBridge22 : (q11EdgeS000G021082F00AtanReduced * ((q11EdgeS000G021082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G021082F00AtanReduced * ((q11EdgeS000G021082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (908279730712246450941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (908279730712246450941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (11801935787500000000 : Int) * 1 * (908279730712246450941 : Int) = (11801935787500000000 : Int) * 908279730712246450941 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G021082F00AtanReduced - ((q11EdgeS000G021082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G021082F00AtanReduced * ((q11EdgeS000G021082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (11801935787500000000) (908279730712246450941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G021082F00AtanRatio = N3.frac (11801935787500000000) (908279730712246450941) := rfl
  have hInt35 : (908279730712246450941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (908279730712246450941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (11801935787500000000 : Int) * 908279730712246450941 = (11801935787500000000 : Int) * 908279730712246450941 := rfl
  have hBridge38 : ((q11EdgeS000G021082F00AtanReduced - ((q11EdgeS000G021082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G021082F00AtanReduced * ((q11EdgeS000G021082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G021082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G021082F00AtanDown_exact : rdn q11EdgeS000G021082F00AtanRatio = q11EdgeS000G021082F00AtanDown := by
  have hBridge1 : q11EdgeS000G021082F00AtanRatio = N3.frac (11801935787500000000) (908279730712246450941) := rfl
  have hInt2 : 0 < (908279730712246450941 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (14286750204 : Int) * 908279730712246450941 ≤ (11801935787500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 579701385320392258036 rfl
  have hInt4 : (11801935787500000000 : Int) * 1099511627776 < ((14286750204 : Int)+1) * 908279730712246450941 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 328578345391854192904 rfl
  have hBridge5 : (rdn q11EdgeS000G021082F00AtanRatio) = N3.frac (14286750204) 1099511627776 := root129_rdn_cert (14286750204 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G021082F00AtanDown = N3.frac (3571687551) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14286750204 : Int) * 274877906944 = (3571687551 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G021082F00AtanRatio) = q11EdgeS000G021082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G021082F00AtanUp_exact : rup q11EdgeS000G021082F00AtanRatio = q11EdgeS000G021082F00AtanUp := by
  have hBridge1 : q11EdgeS000G021082F00AtanRatio = N3.frac (11801935787500000000) (908279730712246450941) := rfl
  have hInt2 : 0 < (908279730712246450941 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((14286750205 : Int)-1) * 908279730712246450941 < (11801935787500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 579701385320392258035 rfl
  have hInt4 : (11801935787500000000 : Int) * 1099511627776 ≤ (14286750205 : Int) * 908279730712246450941 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 328578345391854192905 rfl
  have hBridge5 : (rup q11EdgeS000G021082F00AtanRatio) = N3.frac (14286750205) 1099511627776 := root129_rup_cert (14286750205 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G021082F00AtanUp = N3.frac (14286750205) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14286750205 : Int) * 1099511627776 = (14286750205 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G021082F00AtanRatio) = q11EdgeS000G021082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G021082F00AtanH0 : Rat := ((948057420825509146225112058093950264359113711379649195751973140258151549622248079136299222971317341064573842533101277 : Rat) / (385 * 2 ^ 380))
def q11EdgeS000G021082F00AtanH1 : Rat := ((12546870614250747870441668086414323019381344596669246923828912787015663271691860110251581267049 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS000G021082F00AtanH2 : Rat := ((33210649207208367191471917358332747447682962573398107684964231493871837 : Rat) / (385 * 2 ^ 228))
def q11EdgeS000G021082F00AtanH3 : Rat := ((62790653020583405615581420400794576880352424455 : Rat) / (77 * 2 ^ 152))
def q11EdgeS000G021082F00AtanH4 : Rat := ((831021688417399842212087 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G021082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G021082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G021082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G021082F00AtanP1 : Rat := ((12756951961968377601 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G021082F00AtanP2 : Rat := ((162739823359968838594068606300118515201 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G021082F00AtanP3 : Rat := ((2076064108902341684133986373461314216824127512927026412801 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G021082F00AtanP4 : Rat := ((26484250107233859286206152437038560242850890195743824886566882778452868070401 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G021082F00AtanP5 : Rat := ((337858306366738196089892753983491876411073004425655783188798823372459178947822725879945419488001 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G021082F00AtanP6 : Rat := ((4310042184272474031979904860733995179859624462803974587922916913231930890919921788774457445171324132254690056665601 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G021082F00AtanH6_exact : hsum (-q11EdgeS000G021082F00AtanDown ^ 2) 6 0 = q11EdgeS000G021082F00AtanH6 := by
  have hBridge1 : q11EdgeS000G021082F00AtanDown = N3.frac (3571687551) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3571687551 : Int) * (3571687551 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (12756951961968377601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G021082F00AtanDown * q11EdgeS000G021082F00AtanDown) = N3.frac (12756951961968377601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F00AtanDown ^ 2) = (q11EdgeS000G021082F00AtanDown * q11EdgeS000G021082F00AtanDown) := pow_two q11EdgeS000G021082F00AtanDown
  have hBridge8 : (q11EdgeS000G021082F00AtanDown ^ 2) = N3.frac (12756951961968377601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082F00AtanDown ^ 2)) = N3.frac (-12756951961968377601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12756951961968377601) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G021082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G021082F00AtanH5_exact : hsum (-q11EdgeS000G021082F00AtanDown ^ 2) 5 1 = q11EdgeS000G021082F00AtanH5 := by
  have hBridge1 : q11EdgeS000G021082F00AtanDown = N3.frac (3571687551) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3571687551 : Int) * (3571687551 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (12756951961968377601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G021082F00AtanDown * q11EdgeS000G021082F00AtanDown) = N3.frac (12756951961968377601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F00AtanDown ^ 2) = (q11EdgeS000G021082F00AtanDown * q11EdgeS000G021082F00AtanDown) := pow_two q11EdgeS000G021082F00AtanDown
  have hBridge8 : (q11EdgeS000G021082F00AtanDown ^ 2) = N3.frac (12756951961968377601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082F00AtanDown ^ 2)) = N3.frac (-12756951961968377601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12756951961968377601) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-12756951961968377601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G021082F00AtanDown ^ 2)) * q11EdgeS000G021082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G021082F00AtanDown ^ 2)) * q11EdgeS000G021082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G021082F00AtanDown ^ 2)) * q11EdgeS000G021082F00AtanH6)) = q11EdgeS000G021082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082F00AtanDown ^ 2) 5 0 q11EdgeS000G021082F00AtanH6 q11EdgeS000G021082F00AtanH5 q11EdgeS000G021082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_74a2da18d45328c9 : q11EdgeS000G021082F00AtanH4 = N3.frac (831021688417399842212087) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G021082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082F00AtanH4_exact : hsum (-q11EdgeS000G021082F00AtanDown ^ 2) 4 2 = q11EdgeS000G021082F00AtanH4 := by
  have hBridge1 : q11EdgeS000G021082F00AtanDown = N3.frac (3571687551) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3571687551 : Int) * (3571687551 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (12756951961968377601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G021082F00AtanDown * q11EdgeS000G021082F00AtanDown) = N3.frac (12756951961968377601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F00AtanDown ^ 2) = (q11EdgeS000G021082F00AtanDown * q11EdgeS000G021082F00AtanDown) := pow_two q11EdgeS000G021082F00AtanDown
  have hBridge8 : (q11EdgeS000G021082F00AtanDown ^ 2) = N3.frac (12756951961968377601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082F00AtanDown ^ 2)) = N3.frac (-12756951961968377601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12756951961968377601) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082F00AtanH4 = N3.frac (831021688417399842212087) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_74a2da18d45328c9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12756951961968377601 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-12756951961968377601 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G021082F00AtanDown ^ 2)) * q11EdgeS000G021082F00AtanH5) = N3.frac (-12756951961968377601) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-12756951961968377601 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (831021688417399842212087 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G021082F00AtanDown ^ 2)) * q11EdgeS000G021082F00AtanH5)) = N3.frac (831021688417399842212087) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (831021688417399842212087 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (831021688417399842212087 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G021082F00AtanDown ^ 2)) * q11EdgeS000G021082F00AtanH5)) = q11EdgeS000G021082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082F00AtanDown ^ 2) 4 1 q11EdgeS000G021082F00AtanH5 q11EdgeS000G021082F00AtanH4 q11EdgeS000G021082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_eaf70e346c362298 : q11EdgeS000G021082F00AtanH3 = N3.frac (62790653020583405615581420400794576880352424455) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G021082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082F00AtanH3_exact : hsum (-q11EdgeS000G021082F00AtanDown ^ 2) 3 3 = q11EdgeS000G021082F00AtanH3 := by
  have hBridge1 : q11EdgeS000G021082F00AtanDown = N3.frac (3571687551) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3571687551 : Int) * (3571687551 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (12756951961968377601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G021082F00AtanDown * q11EdgeS000G021082F00AtanDown) = N3.frac (12756951961968377601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F00AtanDown ^ 2) = (q11EdgeS000G021082F00AtanDown * q11EdgeS000G021082F00AtanDown) := pow_two q11EdgeS000G021082F00AtanDown
  have hBridge8 : (q11EdgeS000G021082F00AtanDown ^ 2) = N3.frac (12756951961968377601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082F00AtanDown ^ 2)) = N3.frac (-12756951961968377601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12756951961968377601) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082F00AtanH3 = N3.frac (62790653020583405615581420400794576880352424455) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_eaf70e346c362298
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082F00AtanH4 = N3.frac (831021688417399842212087) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_74a2da18d45328c9
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12756951961968377601 : Int) * (831021688417399842212087 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-1177922639832735854737464997601302926918143 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G021082F00AtanDown ^ 2)) * q11EdgeS000G021082F00AtanH4) = N3.frac (-1177922639832735854737464997601302926918143) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-1177922639832735854737464997601302926918143 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62790653020583405615581420400794576880352424455 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G021082F00AtanDown ^ 2)) * q11EdgeS000G021082F00AtanH4)) = N3.frac (62790653020583405615581420400794576880352424455) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62790653020583405615581420400794576880352424455 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62790653020583405615581420400794576880352424455 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G021082F00AtanDown ^ 2)) * q11EdgeS000G021082F00AtanH4)) = q11EdgeS000G021082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082F00AtanDown ^ 2) 3 2 q11EdgeS000G021082F00AtanH4 q11EdgeS000G021082F00AtanH3 q11EdgeS000G021082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4eedb001fc12375b : q11EdgeS000G021082F00AtanH2 = N3.frac (33210649207208367191471917358332747447682962573398107684964231493871837) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G021082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082F00AtanH2_exact : hsum (-q11EdgeS000G021082F00AtanDown ^ 2) 2 4 = q11EdgeS000G021082F00AtanH2 := by
  have hBridge1 : q11EdgeS000G021082F00AtanDown = N3.frac (3571687551) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3571687551 : Int) * (3571687551 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (12756951961968377601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G021082F00AtanDown * q11EdgeS000G021082F00AtanDown) = N3.frac (12756951961968377601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F00AtanDown ^ 2) = (q11EdgeS000G021082F00AtanDown * q11EdgeS000G021082F00AtanDown) := pow_two q11EdgeS000G021082F00AtanDown
  have hBridge8 : (q11EdgeS000G021082F00AtanDown ^ 2) = N3.frac (12756951961968377601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082F00AtanDown ^ 2)) = N3.frac (-12756951961968377601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12756951961968377601) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082F00AtanH2 = N3.frac (33210649207208367191471917358332747447682962573398107684964231493871837) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_4eedb001fc12375b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082F00AtanH3 = N3.frac (62790653020583405615581420400794576880352424455) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_eaf70e346c362298
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-12756951961968377601 : Int) * (62790653020583405615581420400794576880352424455 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-801017344244207111569045775087508447599871034375522351083266632455 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G021082F00AtanDown ^ 2)) * q11EdgeS000G021082F00AtanH3) = N3.frac (-801017344244207111569045775087508447599871034375522351083266632455) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-801017344244207111569045775087508447599871034375522351083266632455 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33210649207208367191471917358332747447682962573398107684964231493871837 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G021082F00AtanDown ^ 2)) * q11EdgeS000G021082F00AtanH3)) = N3.frac (33210649207208367191471917358332747447682962573398107684964231493871837) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33210649207208367191471917358332747447682962573398107684964231493871837 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33210649207208367191471917358332747447682962573398107684964231493871837 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G021082F00AtanDown ^ 2)) * q11EdgeS000G021082F00AtanH3)) = q11EdgeS000G021082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082F00AtanDown ^ 2) 2 3 q11EdgeS000G021082F00AtanH3 q11EdgeS000G021082F00AtanH2 q11EdgeS000G021082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_903ddeb4156d64a9 : q11EdgeS000G021082F00AtanH1 = N3.frac (12546870614250747870441668086414323019381344596669246923828912787015663271691860110251581267049) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G021082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082F00AtanH1_exact : hsum (-q11EdgeS000G021082F00AtanDown ^ 2) 1 5 = q11EdgeS000G021082F00AtanH1 := by
  have hBridge1 : q11EdgeS000G021082F00AtanDown = N3.frac (3571687551) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3571687551 : Int) * (3571687551 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (12756951961968377601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G021082F00AtanDown * q11EdgeS000G021082F00AtanDown) = N3.frac (12756951961968377601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F00AtanDown ^ 2) = (q11EdgeS000G021082F00AtanDown * q11EdgeS000G021082F00AtanDown) := pow_two q11EdgeS000G021082F00AtanDown
  have hBridge8 : (q11EdgeS000G021082F00AtanDown ^ 2) = N3.frac (12756951961968377601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082F00AtanDown ^ 2)) = N3.frac (-12756951961968377601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12756951961968377601) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082F00AtanH1 = N3.frac (12546870614250747870441668086414323019381344596669246923828912787015663271691860110251581267049) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_903ddeb4156d64a9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082F00AtanH2 = N3.frac (33210649207208367191471917358332747447682962573398107684964231493871837) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_4eedb001fc12375b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-12756951961968377601 : Int) * (33210649207208367191471917358332747447682962573398107684964231493871837 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-423666656562140323985784729148817565233569437640126696570793669108511616764666612715523037 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G021082F00AtanDown ^ 2)) * q11EdgeS000G021082F00AtanH2) = N3.frac (-423666656562140323985784729148817565233569437640126696570793669108511616764666612715523037) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-423666656562140323985784729148817565233569437640126696570793669108511616764666612715523037 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12546870614250747870441668086414323019381344596669246923828912787015663271691860110251581267049 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G021082F00AtanDown ^ 2)) * q11EdgeS000G021082F00AtanH2)) = N3.frac (12546870614250747870441668086414323019381344596669246923828912787015663271691860110251581267049) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12546870614250747870441668086414323019381344596669246923828912787015663271691860110251581267049 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12546870614250747870441668086414323019381344596669246923828912787015663271691860110251581267049 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G021082F00AtanDown ^ 2)) * q11EdgeS000G021082F00AtanH2)) = q11EdgeS000G021082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082F00AtanDown ^ 2) 1 4 q11EdgeS000G021082F00AtanH2 q11EdgeS000G021082F00AtanH1 q11EdgeS000G021082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4f2d04aa3726aa3f : q11EdgeS000G021082F00AtanH0 = N3.frac (948057420825509146225112058093950264359113711379649195751973140258151549622248079136299222971317341064573842533101277) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G021082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082F00AtanH0_exact : hsum (-q11EdgeS000G021082F00AtanDown ^ 2) 0 6 = q11EdgeS000G021082F00AtanH0 := by
  have hBridge1 : q11EdgeS000G021082F00AtanDown = N3.frac (3571687551) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3571687551 : Int) * (3571687551 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (12756951961968377601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G021082F00AtanDown * q11EdgeS000G021082F00AtanDown) = N3.frac (12756951961968377601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F00AtanDown ^ 2) = (q11EdgeS000G021082F00AtanDown * q11EdgeS000G021082F00AtanDown) := pow_two q11EdgeS000G021082F00AtanDown
  have hBridge8 : (q11EdgeS000G021082F00AtanDown ^ 2) = N3.frac (12756951961968377601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082F00AtanDown ^ 2)) = N3.frac (-12756951961968377601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12756951961968377601) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082F00AtanH0 = N3.frac (948057420825509146225112058093950264359113711379649195751973140258151549622248079136299222971317341064573842533101277) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_4f2d04aa3726aa3f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082F00AtanH1 = N3.frac (12546870614250747870441668086414323019381344596669246923828912787015663271691860110251581267049) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_903ddeb4156d64a9
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-12756951961968377601 : Int) * (12546870614250747870441668086414323019381344596669246923828912787015663271691860110251581267049 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-53353275233009820352344315755442825617514815925614695532669781511130504403551200856558786850941542335643483656483 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G021082F00AtanDown ^ 2)) * q11EdgeS000G021082F00AtanH1) = N3.frac (-53353275233009820352344315755442825617514815925614695532669781511130504403551200856558786850941542335643483656483) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-53353275233009820352344315755442825617514815925614695532669781511130504403551200856558786850941542335643483656483 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (948057420825509146225112058093950264359113711379649195751973140258151549622248079136299222971317341064573842533101277 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G021082F00AtanDown ^ 2)) * q11EdgeS000G021082F00AtanH1)) = N3.frac (948057420825509146225112058093950264359113711379649195751973140258151549622248079136299222971317341064573842533101277) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (948057420825509146225112058093950264359113711379649195751973140258151549622248079136299222971317341064573842533101277 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (948057420825509146225112058093950264359113711379649195751973140258151549622248079136299222971317341064573842533101277 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G021082F00AtanDown ^ 2)) * q11EdgeS000G021082F00AtanH1)) = q11EdgeS000G021082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082F00AtanDown ^ 2) 0 5 q11EdgeS000G021082F00AtanH1 q11EdgeS000G021082F00AtanH0 q11EdgeS000G021082F00AtanH1_exact hBridge33
theorem q11EdgeS000G021082F00AtanP0_exact : (q11EdgeS000G021082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G021082F00AtanP0 := by
  have hBridge1 : q11EdgeS000G021082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G021082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_48de5196b7b77102 : q11EdgeS000G021082F00AtanP1 = N3.frac (12756951961968377601) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G021082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082F00AtanP1_exact : (q11EdgeS000G021082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G021082F00AtanP1 := by
  have hBridge1 : q11EdgeS000G021082F00AtanP1 = N3.frac (12756951961968377601) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_48de5196b7b77102
  have hBridge2 : q11EdgeS000G021082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G021082F00AtanDown = N3.frac (3571687551) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3571687551 : Int) * (3571687551 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (12756951961968377601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G021082F00AtanDown * q11EdgeS000G021082F00AtanDown) = N3.frac (12756951961968377601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082F00AtanDown ^ 2) = (q11EdgeS000G021082F00AtanDown * q11EdgeS000G021082F00AtanDown) := pow_two q11EdgeS000G021082F00AtanDown
  have hBridge10 : (q11EdgeS000G021082F00AtanDown ^ 2) = N3.frac (12756951961968377601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (12756951961968377601 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (12756951961968377601 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082F00AtanP0 * (q11EdgeS000G021082F00AtanDown ^ 2)) = N3.frac (12756951961968377601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12756951961968377601 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (12756951961968377601 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082F00AtanP0 * (q11EdgeS000G021082F00AtanDown ^ 2)) = q11EdgeS000G021082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082F00AtanDown ^ 2) 0 q11EdgeS000G021082F00AtanP0 q11EdgeS000G021082F00AtanP1 q11EdgeS000G021082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2dd9c590ab2ac9aa : q11EdgeS000G021082F00AtanP2 = N3.frac (162739823359968838594068606300118515201) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G021082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082F00AtanP2_exact : (q11EdgeS000G021082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G021082F00AtanP2 := by
  have hBridge1 : q11EdgeS000G021082F00AtanP2 = N3.frac (162739823359968838594068606300118515201) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_2dd9c590ab2ac9aa
  have hBridge2 : q11EdgeS000G021082F00AtanP1 = N3.frac (12756951961968377601) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_48de5196b7b77102
  have hBridge3 : q11EdgeS000G021082F00AtanDown = N3.frac (3571687551) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3571687551 : Int) * (3571687551 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (12756951961968377601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G021082F00AtanDown * q11EdgeS000G021082F00AtanDown) = N3.frac (12756951961968377601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082F00AtanDown ^ 2) = (q11EdgeS000G021082F00AtanDown * q11EdgeS000G021082F00AtanDown) := pow_two q11EdgeS000G021082F00AtanDown
  have hBridge10 : (q11EdgeS000G021082F00AtanDown ^ 2) = N3.frac (12756951961968377601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12756951961968377601 : Int) * (12756951961968377601 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (162739823359968838594068606300118515201 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082F00AtanP1 * (q11EdgeS000G021082F00AtanDown ^ 2)) = N3.frac (162739823359968838594068606300118515201) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (162739823359968838594068606300118515201 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (162739823359968838594068606300118515201 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082F00AtanP1 * (q11EdgeS000G021082F00AtanDown ^ 2)) = q11EdgeS000G021082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082F00AtanDown ^ 2) 1 q11EdgeS000G021082F00AtanP1 q11EdgeS000G021082F00AtanP2 q11EdgeS000G021082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_00dc47dadaf9a169 : q11EdgeS000G021082F00AtanP3 = N3.frac (2076064108902341684133986373461314216824127512927026412801) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G021082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082F00AtanP3_exact : (q11EdgeS000G021082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G021082F00AtanP3 := by
  have hBridge1 : q11EdgeS000G021082F00AtanP3 = N3.frac (2076064108902341684133986373461314216824127512927026412801) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_00dc47dadaf9a169
  have hBridge2 : q11EdgeS000G021082F00AtanP2 = N3.frac (162739823359968838594068606300118515201) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_2dd9c590ab2ac9aa
  have hBridge3 : q11EdgeS000G021082F00AtanDown = N3.frac (3571687551) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3571687551 : Int) * (3571687551 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (12756951961968377601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G021082F00AtanDown * q11EdgeS000G021082F00AtanDown) = N3.frac (12756951961968377601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082F00AtanDown ^ 2) = (q11EdgeS000G021082F00AtanDown * q11EdgeS000G021082F00AtanDown) := pow_two q11EdgeS000G021082F00AtanDown
  have hBridge10 : (q11EdgeS000G021082F00AtanDown ^ 2) = N3.frac (12756951961968377601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (162739823359968838594068606300118515201 : Int) * (12756951961968377601 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (2076064108902341684133986373461314216824127512927026412801 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082F00AtanP2 * (q11EdgeS000G021082F00AtanDown ^ 2)) = N3.frac (2076064108902341684133986373461314216824127512927026412801) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2076064108902341684133986373461314216824127512927026412801 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (2076064108902341684133986373461314216824127512927026412801 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082F00AtanP2 * (q11EdgeS000G021082F00AtanDown ^ 2)) = q11EdgeS000G021082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082F00AtanDown ^ 2) 2 q11EdgeS000G021082F00AtanP2 q11EdgeS000G021082F00AtanP3 q11EdgeS000G021082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_42958ba0c5a21e37 : q11EdgeS000G021082F00AtanP4 = N3.frac (26484250107233859286206152437038560242850890195743824886566882778452868070401) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G021082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082F00AtanP4_exact : (q11EdgeS000G021082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G021082F00AtanP4 := by
  have hBridge1 : q11EdgeS000G021082F00AtanP4 = N3.frac (26484250107233859286206152437038560242850890195743824886566882778452868070401) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_42958ba0c5a21e37
  have hBridge2 : q11EdgeS000G021082F00AtanP3 = N3.frac (2076064108902341684133986373461314216824127512927026412801) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_00dc47dadaf9a169
  have hBridge3 : q11EdgeS000G021082F00AtanDown = N3.frac (3571687551) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3571687551 : Int) * (3571687551 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (12756951961968377601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G021082F00AtanDown * q11EdgeS000G021082F00AtanDown) = N3.frac (12756951961968377601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082F00AtanDown ^ 2) = (q11EdgeS000G021082F00AtanDown * q11EdgeS000G021082F00AtanDown) := pow_two q11EdgeS000G021082F00AtanDown
  have hBridge10 : (q11EdgeS000G021082F00AtanDown ^ 2) = N3.frac (12756951961968377601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2076064108902341684133986373461314216824127512927026412801 : Int) * (12756951961968377601 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (26484250107233859286206152437038560242850890195743824886566882778452868070401 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082F00AtanP3 * (q11EdgeS000G021082F00AtanDown ^ 2)) = N3.frac (26484250107233859286206152437038560242850890195743824886566882778452868070401) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26484250107233859286206152437038560242850890195743824886566882778452868070401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (26484250107233859286206152437038560242850890195743824886566882778452868070401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082F00AtanP3 * (q11EdgeS000G021082F00AtanDown ^ 2)) = q11EdgeS000G021082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082F00AtanDown ^ 2) 3 q11EdgeS000G021082F00AtanP3 q11EdgeS000G021082F00AtanP4 q11EdgeS000G021082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_cd98d6fc833de8bf : q11EdgeS000G021082F00AtanP5 = N3.frac (337858306366738196089892753983491876411073004425655783188798823372459178947822725879945419488001) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G021082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082F00AtanP5_exact : (q11EdgeS000G021082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G021082F00AtanP5 := by
  have hBridge1 : q11EdgeS000G021082F00AtanP5 = N3.frac (337858306366738196089892753983491876411073004425655783188798823372459178947822725879945419488001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_cd98d6fc833de8bf
  have hBridge2 : q11EdgeS000G021082F00AtanP4 = N3.frac (26484250107233859286206152437038560242850890195743824886566882778452868070401) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_42958ba0c5a21e37
  have hBridge3 : q11EdgeS000G021082F00AtanDown = N3.frac (3571687551) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3571687551 : Int) * (3571687551 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (12756951961968377601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G021082F00AtanDown * q11EdgeS000G021082F00AtanDown) = N3.frac (12756951961968377601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082F00AtanDown ^ 2) = (q11EdgeS000G021082F00AtanDown * q11EdgeS000G021082F00AtanDown) := pow_two q11EdgeS000G021082F00AtanDown
  have hBridge10 : (q11EdgeS000G021082F00AtanDown ^ 2) = N3.frac (12756951961968377601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26484250107233859286206152437038560242850890195743824886566882778452868070401 : Int) * (12756951961968377601 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (337858306366738196089892753983491876411073004425655783188798823372459178947822725879945419488001 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082F00AtanP4 * (q11EdgeS000G021082F00AtanDown ^ 2)) = N3.frac (337858306366738196089892753983491876411073004425655783188798823372459178947822725879945419488001) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (337858306366738196089892753983491876411073004425655783188798823372459178947822725879945419488001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (337858306366738196089892753983491876411073004425655783188798823372459178947822725879945419488001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082F00AtanP4 * (q11EdgeS000G021082F00AtanDown ^ 2)) = q11EdgeS000G021082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082F00AtanDown ^ 2) 4 q11EdgeS000G021082F00AtanP4 q11EdgeS000G021082F00AtanP5 q11EdgeS000G021082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_cb934b6ac4c09e68 : q11EdgeS000G021082F00AtanP6 = N3.frac (4310042184272474031979904860733995179859624462803974587922916913231930890919921788774457445171324132254690056665601) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G021082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082F00AtanP6_exact : (q11EdgeS000G021082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G021082F00AtanP6 := by
  have hBridge1 : q11EdgeS000G021082F00AtanP6 = N3.frac (4310042184272474031979904860733995179859624462803974587922916913231930890919921788774457445171324132254690056665601) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_cb934b6ac4c09e68
  have hBridge2 : q11EdgeS000G021082F00AtanP5 = N3.frac (337858306366738196089892753983491876411073004425655783188798823372459178947822725879945419488001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_cd98d6fc833de8bf
  have hBridge3 : q11EdgeS000G021082F00AtanDown = N3.frac (3571687551) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3571687551 : Int) * (3571687551 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (12756951961968377601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G021082F00AtanDown * q11EdgeS000G021082F00AtanDown) = N3.frac (12756951961968377601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082F00AtanDown ^ 2) = (q11EdgeS000G021082F00AtanDown * q11EdgeS000G021082F00AtanDown) := pow_two q11EdgeS000G021082F00AtanDown
  have hBridge10 : (q11EdgeS000G021082F00AtanDown ^ 2) = N3.frac (12756951961968377601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (337858306366738196089892753983491876411073004425655783188798823372459178947822725879945419488001 : Int) * (12756951961968377601 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (4310042184272474031979904860733995179859624462803974587922916913231930890919921788774457445171324132254690056665601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082F00AtanP5 * (q11EdgeS000G021082F00AtanDown ^ 2)) = N3.frac (4310042184272474031979904860733995179859624462803974587922916913231930890919921788774457445171324132254690056665601) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4310042184272474031979904860733995179859624462803974587922916913231930890919921788774457445171324132254690056665601 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (4310042184272474031979904860733995179859624462803974587922916913231930890919921788774457445171324132254690056665601 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082F00AtanP5 * (q11EdgeS000G021082F00AtanDown ^ 2)) = q11EdgeS000G021082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082F00AtanDown ^ 2) 5 q11EdgeS000G021082F00AtanP5 q11EdgeS000G021082F00AtanP6 q11EdgeS000G021082F00AtanP5_exact hBridge19
def q11EdgeS000G021082F00AtanSeries : QI := ⟨((3326068006695554854167906194076730542432188903746498688087390507754063131043822154403384843846093751357518784892258454839009220269031165853217178950401 : Rat) / (5005 * 2 ^ 494)), ((3326068006928375834334286846732980609724363351110253489702218155765928497299678064742579146978688137810316491936208752976196729549309271575874483086591 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS000G021082F00AtanShifted : QI := ⟨((3326068006695554854167906194076730542432188903746498688087390507754063131043822154403384843846093751357518784892258454839009220269031165853217178950401 : Rat) / (5005 * 2 ^ 494)), ((3326068006928375834334286846732980609724363351110253489702218155765928497299678064742579146978688137810316491936208752976196729549309271575874483086591 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS000G021082F00AtanPositive : QI := ⟨((7606145892296043529085090990031288323736624414691652177731505553225841678758541807889750728618408214631611306158147742429971788935426831697203517540569869194919837757 : Rat) / (95462799072265625 * 2 ^ 494)), ((7606145892300484236891608162407384856857429212339364103264195373955033899862804322227145616916774588846776947260720592005694286596609112936014452951360593341631528899 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS000G021082F00AtanValue : QI := ⟨((1712822879935 : Rat) / 1099511627776), ((1712822879937 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_12939793a274cdac : q11EdgeS000G021082F00AtanSeries.lo = N3.frac (3326068006695554854167906194076730542432188903746498688087390507754063131043822154403384843846093751357518784892258454839009220269031165853217178950401) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G021082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fc56796241c6bca3 : q11EdgeS000G021082F00AtanSeries.hi = N3.frac (3326068006928375834334286846732980609724363351110253489702218155765928497299678064742579146978688137810316491936208752976196729549309271575874483086591) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G021082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082F00AtanSeries_exact : atser q11EdgeS000G021082F00AtanRatio = q11EdgeS000G021082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G021082F00AtanRatio q11EdgeS000G021082F00AtanDown q11EdgeS000G021082F00AtanUp q11EdgeS000G021082F00AtanH0 q11EdgeS000G021082F00AtanP6 q11EdgeS000G021082F00AtanSeries
    q11EdgeS000G021082F00AtanDown_exact q11EdgeS000G021082F00AtanUp_exact q11EdgeS000G021082F00AtanH0_exact q11EdgeS000G021082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082F00AtanDown = N3.frac (3571687551) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G021082F00AtanUp = N3.frac (14286750205) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G021082F00AtanH0 = N3.frac (948057420825509146225112058093950264359113711379649195751973140258151549622248079136299222971317341064573842533101277) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_4f2d04aa3726aa3f
  have hBridge7 : q11EdgeS000G021082F00AtanP6 = N3.frac (4310042184272474031979904860733995179859624462803974587922916913231930890919921788774457445171324132254690056665601) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_cb934b6ac4c09e68
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (3571687551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3571687551 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G021082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (3571687551 : Int) * (948057420825509146225112058093950264359113711379649195751973140258151549622248079136299222971317341064573842533101277 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (3386164887595639160808871381474150947624605436328100067214484548746416816057142216884782766897627377150759480495712136483102627 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G021082F00AtanDown * q11EdgeS000G021082F00AtanH0) = N3.frac (3386164887595639160808871381474150947624605436328100067214484548746416816057142216884782766897627377150759480495712136483102627) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3571687551 : Int) * (4310042184272474031979904860733995179859624462803974587922916913231930890919921788774457445171324132254690056665601 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (15394124013850843491993402073247999306398626621332018589004637286597834738791023590859381203697683465359954036756011661633151 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G021082F00AtanDown * q11EdgeS000G021082F00AtanP6) = N3.frac (15394124013850843491993402073247999306398626621332018589004637286597834738791023590859381203697683465359954036756011661633151) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (15394124013850843491993402073247999306398626621332018589004637286597834738791023590859381203697683465359954036756011661633151 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (15394124013850843491993402073247999306398626621332018589004637286597834738791023590859381203697683465359954036756011661633151 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G021082F00AtanDown * q11EdgeS000G021082F00AtanP6) / (13 : Rat)) = N3.frac (15394124013850843491993402073247999306398626621332018589004637286597834738791023590859381203697683465359954036756011661633151) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((3386164887595639160808871381474150947624605436328100067214484548746416816057142216884782766897627377150759480495712136483102627 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (15394124013850843491993402073247999306398626621332018589004637286597834738791023590859381203697683465359954036756011661633151 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (3326068006695554854167906194076730542432188903746498688087390507754063131043822154403384843846093751357518784892258454839009220269031165853217178950401 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G021082F00AtanDown * q11EdgeS000G021082F00AtanH0) - ((q11EdgeS000G021082F00AtanDown * q11EdgeS000G021082F00AtanP6) / (13 : Rat))) = N3.frac (3326068006695554854167906194076730542432188903746498688087390507754063131043822154403384843846093751357518784892258454839009220269031165853217178950401) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((3386164887595639160808871381474150947624605436328100067214484548746416816057142216884782766897627377150759480495712136483102627 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (15394124013850843491993402073247999306398626621332018589004637286597834738791023590859381203697683465359954036756011661633151 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (3326068006695554854167918047552221207581677738666095089046856434696561556698135687974095524178842620445683746615785302055277547433639467982196636476671 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G021082F00AtanDown * q11EdgeS000G021082F00AtanH0) + ((q11EdgeS000G021082F00AtanDown * q11EdgeS000G021082F00AtanP6) / (13 : Rat))) = N3.frac (3326068006695554854167918047552221207581677738666095089046856434696561556698135687974095524178842620445683746615785302055277547433639467982196636476671) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((14286750205 : Int) * 274877906944 - (3571687551 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G021082F00AtanUp - q11EdgeS000G021082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((3326068006695554854167918047552221207581677738666095089046856434696561556698135687974095524178842620445683746615785302055277547433639467982196636476671 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (3326068006928375834334286846732980609724363351110253489702218155765928497299678064742579146978688137810316491936208752976196729549309271575874483086591 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G021082F00AtanDown * q11EdgeS000G021082F00AtanH0) + ((q11EdgeS000G021082F00AtanDown * q11EdgeS000G021082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G021082F00AtanUp - q11EdgeS000G021082F00AtanDown)) = N3.frac (3326068006928375834334286846732980609724363351110253489702218155765928497299678064742579146978688137810316491936208752976196729549309271575874483086591) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G021082F00AtanSeries.lo = N3.frac (3326068006695554854167906194076730542432188903746498688087390507754063131043822154403384843846093751357518784892258454839009220269031165853217178950401) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_12939793a274cdac
  have hBridge52 : q11EdgeS000G021082F00AtanSeries.hi = N3.frac (3326068006928375834334286846732980609724363351110253489702218155765928497299678064742579146978688137810316491936208752976196729549309271575874483086591) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fc56796241c6bca3
  have hInt53 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (3326068006695554854167906194076730542432188903746498688087390507754063131043822154403384843846093751357518784892258454839009220269031165853217178950401 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (3326068006695554854167906194076730542432188903746498688087390507754063131043822154403384843846093751357518784892258454839009220269031165853217178950401 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G021082F00AtanDown * q11EdgeS000G021082F00AtanH0) - ((q11EdgeS000G021082F00AtanDown * q11EdgeS000G021082F00AtanP6) / (13 : Rat))) = q11EdgeS000G021082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (3326068006928375834334286846732980609724363351110253489702218155765928497299678064742579146978688137810316491936208752976196729549309271575874483086591 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (3326068006928375834334286846732980609724363351110253489702218155765928497299678064742579146978688137810316491936208752976196729549309271575874483086591 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G021082F00AtanDown * q11EdgeS000G021082F00AtanH0) + ((q11EdgeS000G021082F00AtanDown * q11EdgeS000G021082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G021082F00AtanUp - q11EdgeS000G021082F00AtanDown)) = q11EdgeS000G021082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a274236f3695c2ce : q11EdgeS000G021082F00AtanShifted.lo = N3.frac (3326068006695554854167906194076730542432188903746498688087390507754063131043822154403384843846093751357518784892258454839009220269031165853217178950401) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G021082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ccb294551b0dfd28 : q11EdgeS000G021082F00AtanShifted.hi = N3.frac (3326068006928375834334286846732980609724363351110253489702218155765928497299678064742579146978688137810316491936208752976196729549309271575874483086591) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G021082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082F00AtanShifted_exact : atanS q11EdgeS000G021082F00AtanReduced = q11EdgeS000G021082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G021082F00AtanReduced q11EdgeS000G021082F00AtanRatio q11EdgeS000G021082F00AtanIndex q11EdgeS000G021082F00AtanSeries q11EdgeS000G021082F00AtanShifted
    q11EdgeS000G021082F00AtanIndex_exact q11EdgeS000G021082F00AtanRatio_exact q11EdgeS000G021082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082F00AtanSeries.lo = N3.frac (3326068006695554854167906194076730542432188903746498688087390507754063131043822154403384843846093751357518784892258454839009220269031165853217178950401) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_12939793a274cdac
  have hBridge5 : q11EdgeS000G021082F00AtanSeries.hi = N3.frac (3326068006928375834334286846732980609724363351110253489702218155765928497299678064742579146978688137810316491936208752976196729549309271575874483086591) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fc56796241c6bca3
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (3326068006695554854167906194076730542432188903746498688087390507754063131043822154403384843846093751357518784892258454839009220269031165853217178950401 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (3326068006695554854167906194076730542432188903746498688087390507754063131043822154403384843846093751357518784892258454839009220269031165853217178950401 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G021082F00AtanSeries.lo) = N3.frac (3326068006695554854167906194076730542432188903746498688087390507754063131043822154403384843846093751357518784892258454839009220269031165853217178950401) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (3326068006928375834334286846732980609724363351110253489702218155765928497299678064742579146978688137810316491936208752976196729549309271575874483086591 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (3326068006928375834334286846732980609724363351110253489702218155765928497299678064742579146978688137810316491936208752976196729549309271575874483086591 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G021082F00AtanSeries.hi) = N3.frac (3326068006928375834334286846732980609724363351110253489702218155765928497299678064742579146978688137810316491936208752976196729549309271575874483086591) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G021082F00AtanShifted.lo = N3.frac (3326068006695554854167906194076730542432188903746498688087390507754063131043822154403384843846093751357518784892258454839009220269031165853217178950401) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a274236f3695c2ce
  have hBridge17 : q11EdgeS000G021082F00AtanShifted.hi = N3.frac (3326068006928375834334286846732980609724363351110253489702218155765928497299678064742579146978688137810316491936208752976196729549309271575874483086591) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ccb294551b0dfd28
  have hInt18 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (3326068006695554854167906194076730542432188903746498688087390507754063131043822154403384843846093751357518784892258454839009220269031165853217178950401 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (3326068006695554854167906194076730542432188903746498688087390507754063131043822154403384843846093751357518784892258454839009220269031165853217178950401 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G021082F00AtanSeries.lo) = q11EdgeS000G021082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (3326068006928375834334286846732980609724363351110253489702218155765928497299678064742579146978688137810316491936208752976196729549309271575874483086591 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (3326068006928375834334286846732980609724363351110253489702218155765928497299678064742579146978688137810316491936208752976196729549309271575874483086591 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G021082F00AtanSeries.hi) = q11EdgeS000G021082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G021082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_abc3b2ee2f1f093f : q11EdgeS000G021082F00AtanPositive.lo = N3.frac (7606145892296043529085090990031288323736624414691652177731505553225841678758541807889750728618408214631611306158147742429971788935426831697203517540569869194919837757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G021082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b00da5499f0adf9f : q11EdgeS000G021082F00AtanPositive.hi = N3.frac (7606145892300484236891608162407384856857429212339364103264195373955033899862804322227145616916774588846776947260720592005694286596609112936014452951360593341631528899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G021082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082F00AtanPositive_exact : atanP q11EdgeS000G021082F00AtanMagnitude = q11EdgeS000G021082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G021082F00AtanMagnitude q11EdgeS000G021082F00AtanReduced q11EdgeS000G021082F00AtanShifted q11EdgeS000G021082F00AtanPositive
    q11EdgeS000G021082F00AtanReduced_exact q11EdgeS000G021082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082F00AtanMagnitude = N3.frac (908279730712246450941) (11801935787500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11801935787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11801935787499999999 rfl
  have hInt7 : (1 : Int) * 11801935787500000000 < (908279730712246450941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 896477794924746450940 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G021082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G021082F00AtanShifted.lo = N3.frac (3326068006695554854167906194076730542432188903746498688087390507754063131043822154403384843846093751357518784892258454839009220269031165853217178950401) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a274236f3695c2ce
  have hBridge24 : q11EdgeS000G021082F00AtanShifted.hi = N3.frac (3326068006928375834334286846732980609724363351110253489702218155765928497299678064742579146978688137810316491936208752976196729549309271575874483086591) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ccb294551b0dfd28
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (3326068006928375834334286846732980609724363351110253489702218155765928497299678064742579146978688137810316491936208752976196729549309271575874483086591 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7606145892296043529085090990031288323736624414691652177731505553225841678758541807889750728618408214631611306158147742429971788935426831697203517540569869194919837757 : Int) * 100000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G021082F00AtanShifted.hi) = N3.frac (7606145892296043529085090990031288323736624414691652177731505553225841678758541807889750728618408214631611306158147742429971788935426831697203517540569869194919837757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (3326068006695554854167906194076730542432188903746498688087390507754063131043822154403384843846093751357518784892258454839009220269031165853217178950401 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7606145892300484236891608162407384856857429212339364103264195373955033899862804322227145616916774588846776947260720592005694286596609112936014452951360593341631528899 : Int) * 200000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G021082F00AtanShifted.lo) = N3.frac (7606145892300484236891608162407384856857429212339364103264195373955033899862804322227145616916774588846776947260720592005694286596609112936014452951360593341631528899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G021082F00AtanPositive.lo = N3.frac (7606145892296043529085090990031288323736624414691652177731505553225841678758541807889750728618408214631611306158147742429971788935426831697203517540569869194919837757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_abc3b2ee2f1f093f
  have hBridge46 : q11EdgeS000G021082F00AtanPositive.hi = N3.frac (7606145892300484236891608162407384856857429212339364103264195373955033899862804322227145616916774588846776947260720592005694286596609112936014452951360593341631528899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b00da5499f0adf9f
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (7606145892296043529085090990031288323736624414691652177731505553225841678758541807889750728618408214631611306158147742429971788935426831697203517540569869194919837757 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7606145892296043529085090990031288323736624414691652177731505553225841678758541807889750728618408214631611306158147742429971788935426831697203517540569869194919837757 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G021082F00AtanShifted.hi) = q11EdgeS000G021082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (7606145892300484236891608162407384856857429212339364103264195373955033899862804322227145616916774588846776947260720592005694286596609112936014452951360593341631528899 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7606145892300484236891608162407384856857429212339364103264195373955033899862804322227145616916774588846776947260720592005694286596609112936014452951360593341631528899 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G021082F00AtanShifted.lo) = q11EdgeS000G021082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G021082F00AtanValue_exact : atanI q11EdgeS000G021082F00AtanArgument = q11EdgeS000G021082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G021082F00AtanArgument q11EdgeS000G021082F00AtanMagnitude q11EdgeS000G021082F00AtanPositive q11EdgeS000G021082F00AtanValue
    q11EdgeS000G021082F00AtanMagnitude_exact q11EdgeS000G021082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082F00AtanArgument = N3.frac (908279730712246450941) (11801935787500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11801935787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11801935787499999999 rfl
  have hInt7 : (0 : Int) * 11801935787500000000 ≤ (908279730712246450941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 908279730712246450941 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G021082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G021082F00AtanPositive.lo = N3.frac (7606145892296043529085090990031288323736624414691652177731505553225841678758541807889750728618408214631611306158147742429971788935426831697203517540569869194919837757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_abc3b2ee2f1f093f
  have hBridge10 : q11EdgeS000G021082F00AtanPositive.hi = N3.frac (7606145892300484236891608162407384856857429212339364103264195373955033899862804322227145616916774588846776947260720592005694286596609112936014452951360593341631528899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b00da5499f0adf9f
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1712822879935 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) ≤ (7606145892296043529085090990031288323736624414691652177731505553225841678758541807889750728618408214631611306158147742429971788935426831697203517540569869194919837757 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3386584514280673609805018234986282303261281398990983461404423021015947082759633633248338246520972629232842903465873006103981922430334333895669093165709442032894738432 rfl
  have hInt13 : (7606145892296043529085090990031288323736624414691652177731505553225841678758541807889750728618408214631611306158147742429971788935426831697203517540569869194919837757 : Int) * 1099511627776 < ((1712822879935 : Int)+1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1496025327697932989590261182237091871823635383520947979236227161148110902488156031971078017801770281909323905991202040018429677030552499841200385234290557967105261567 rfl
  have hBridge14 : (rdn q11EdgeS000G021082F00AtanPositive.lo) = N3.frac (1712822879935) 1099511627776 := root129_rdn_cert (1712822879935 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1712822879937 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (7606145892300484236891608162407384856857429212339364103264195373955033899862804322227145616916774588846776947260720592005694286596609112936014452951360593341631528899 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3386584541123353670948419622329288440962399660854132710423539146796466448639435668267428857138158232247161312634232334692453296503484880386507956598469607343075098623 rfl
  have hInt17 : (7606145892300484236891608162407384856857429212339364103264195373955033899862804322227145616916774588846776947260720592005694286596609112936014452951360593341631528899 : Int) * 1099511627776 ≤ (1712822879937 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1496025300855252928446859794894085734122517121657798730217111035367591536608353996951987407184584678895005496822842711429958302957401953350361521801530392656924901376 rfl
  have hBridge18 : (rup q11EdgeS000G021082F00AtanPositive.hi) = N3.frac (1712822879937) 1099511627776 := root129_rup_cert (1712822879937 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G021082F00AtanValue.lo = N3.frac (1712822879935) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G021082F00AtanValue.hi = N3.frac (1712822879937) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1712822879935 : Int) * 1099511627776 = (1712822879935 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G021082F00AtanPositive.lo) = q11EdgeS000G021082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1712822879937 : Int) * 1099511627776 = (1712822879937 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G021082F00AtanPositive.hi) = q11EdgeS000G021082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G021082F00 : EV := ⟨⟨((277959110577 : Rat) / 1099511627776), ((277959110581 : Rat) / 1099511627776)⟩, ⟨((1172915468975 : Rat) / 1099511627776), ((73307216811 : Rat) / 68719476736)⟩, ⟨((1712822879935 : Rat) / 1099511627776), ((1712822879937 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G021082F00AtU_exact : edge q11EdgeS000G021082F00U q11EdgeS000G021082Y = q11EdgeS000G021082F00 := by
  refine q11Edge082_exact q11EdgeS000G021082F00U q11EdgeS000G021082Y q11EdgeS000G021082F00LogArgument q11EdgeS000G021082F00AtanArgument q11EdgeS000G021082F00LogValue q11EdgeS000G021082F00AtanValue q11EdgeS000G021082F00
    q11EdgeS000G021082F00LogArgument_exact q11EdgeS000G021082F00AtanArgument_exact q11EdgeS000G021082F00LogValue_exact q11EdgeS000G021082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082F00U = N3.frac (908279730712246450941) (312584993459824045000) := rfl
  have hBridge5 : q11EdgeS000G021082Y = N3.frac (2360387157500000) (62516998691964809) := rfl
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
  have hInt17 : 0 < (312584993459824045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312584993459824044999 rfl
  have hInt18 : (0 : Int) * 312584993459824045000 ≤ (908279730712246450941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 908279730712246450941 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G021082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62516998691964809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62516998691964808 rfl
  have hInt22 : (0 : Int) * 62516998691964809 ≤ (2360387157500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2360387157500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G021082F00LogValue.lo = N3.frac (1172915468975) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G021082F00LogValue.hi = N3.frac (73307216811) (34359738368) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1172915468975 : Int) * (1099511627776 : Int) = (1172915468975 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082F00LogValue.lo) = N3.frac (1172915468975) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (73307216811 : Int) * (68719476736 : Int) = (73307216811 : Int) * 2 * 34359738368 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082F00LogValue.hi) = N3.frac (73307216811) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G021082F00AtanValue.lo = N3.frac (1712822879935) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G021082F00AtanValue.hi = N3.frac (1712822879937) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1172915468975 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (73403841199 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082F00LogValue.lo) - (1 : Rat)) = N3.frac (73403841199) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (343690834977361449776494673920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (908279730712246450941 : Int) * (73403841199 : Int) * (343690834977361449776494673920000 : Int) = (66671221117472221649424508118259 : Int) * 312584993459824045000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G021082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082F00LogValue.lo) - (1 : Rat))) = N3.frac (66671221117472221649424508118259) (343690834977361449776494673920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62516998691964809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2148067718608509061103091712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2360387157500000 : Int) * (1712822879935 : Int) * (2148067718608509061103091712 : Int) = (126341410277210576086328125 : Int) * 62516998691964809 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G021082Y * q11EdgeS000G021082F00AtanValue.lo) = N3.frac (126341410277210576086328125) (2148067718608509061103091712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (343690834977361449776494673920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2148067718608509061103091712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (343690834977361449776494673920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((66671221117472221649424508118259 : Int) * 2148067718608509061103091712 + (126341410277210576086328125 : Int) * 343690834977361449776494673920000) * (343690834977361449776494673920000 : Int) = (86885846761825913823237008118259 : Int) * 343690834977361449776494673920000 * 2148067718608509061103091712 := rfl
  have hBridge57 : ((q11EdgeS000G021082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082F00AtanValue.lo)) = N3.frac (86885846761825913823237008118259) (343690834977361449776494673920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((73307216811 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (4587740075 : Int) * 68719476736 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082F00LogValue.hi) - (1 : Rat)) = N3.frac (4587740075) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (859227087443403624441236684800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (908279730712246450941 : Int) * (4587740075 : Int) * (859227087443403624441236684800 : Int) = (166678052795951253450341886423 : Int) * 312584993459824045000 * 68719476736 := rfl
  have hBridge67 : (q11EdgeS000G021082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082F00LogValue.hi) - (1 : Rat))) = N3.frac (166678052795951253450341886423) (859227087443403624441236684800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62516998691964809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2148067718608509061103091712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2360387157500000 : Int) * (1712822879937 : Int) * (2148067718608509061103091712 : Int) = (126341410277358100283671875 : Int) * 62516998691964809 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G021082Y * q11EdgeS000G021082F00AtanValue.hi) = N3.frac (126341410277358100283671875) (2148067718608509061103091712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (859227087443403624441236684800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2148067718608509061103091712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (859227087443403624441236684800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((166678052795951253450341886423 : Int) * 2148067718608509061103091712 + (126341410277358100283671875 : Int) * 859227087443403624441236684800) * (859227087443403624441236684800 : Int) = (217214616906894493563810636423 : Int) * 859227087443403624441236684800 * 2148067718608509061103091712 := rfl
  have hBridge77 : ((q11EdgeS000G021082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082F00AtanValue.hi)) = N3.frac (217214616906894493563810636423) (859227087443403624441236684800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (343690834977361449776494673920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (277959110577 : Int) * 343690834977361449776494673920000 ≤ (86885846761825913823237008118259 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17438575604307325970241745321984 rfl
  have hInt80 : (86885846761825913823237008118259 : Int) * 1099511627776 < ((277959110577 : Int)+1) * 343690834977361449776494673920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 326252259373054123806252928598015 rfl
  have hBridge81 : (rdn ((q11EdgeS000G021082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082F00AtanValue.lo))) = N3.frac (277959110577) 1099511627776 := root129_rdn_cert (277959110577 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (859227087443403624441236684800 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((277959110581 : Int)-1) * 859227087443403624441236684800 < (217214616906894493563810636423 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27457317802089796599438901247 rfl
  have hInt84 : (217214616906894493563810636423 : Int) * 1099511627776 ≤ (277959110581 : Int) * 859227087443403624441236684800 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 831769769641313827841797783552 rfl
  have hBridge85 : (rup ((q11EdgeS000G021082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082F00AtanValue.hi))) = N3.frac (277959110581) 1099511627776 := root129_rup_cert (277959110581 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G021082F00.g.lo = N3.frac (277959110577) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (277959110577 : Int) * 1099511627776 = (277959110577 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G021082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082F00AtanValue.lo))) = q11EdgeS000G021082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G021082F00.g.hi = N3.frac (277959110581) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (277959110581 : Int) * 1099511627776 = (277959110581 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G021082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082F00AtanValue.hi))) = q11EdgeS000G021082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G021082F00.l.lo = N3.frac (1172915468975) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1172915468975 : Int) * 1099511627776 = (1172915468975 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082F00LogValue.lo) = q11EdgeS000G021082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G021082F00.l.hi = N3.frac (73307216811) (68719476736) := rfl
  have hInt102 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (73307216811 : Int) * 68719476736 = (73307216811 : Int) * 68719476736 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082F00LogValue.hi) = q11EdgeS000G021082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G021082F00.a.lo = N3.frac (1712822879935) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1712822879935 : Int) * 1099511627776 = (1712822879935 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G021082F00AtanValue.lo = q11EdgeS000G021082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G021082F00.a.hi = N3.frac (1712822879937) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1712822879937 : Int) * 1099511627776 = (1712822879937 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G021082F00AtanValue.hi = q11EdgeS000G021082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G021082F00_exact : edge (q11EdgeS000G021082X + frequencyEdge 0) q11EdgeS000G021082Y = q11EdgeS000G021082F00 := by
  rw [q11EdgeS000G021082F00U_exact]
  exact q11EdgeS000G021082F00AtU_exact

end Li2Lean.P0.Q11Data
end
