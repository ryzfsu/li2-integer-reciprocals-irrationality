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
def q11EdgeS000G021082E2U : Rat := ((126817247062686338441 : Rat) / 312584993459824045000)
def q11EdgeS000G021082E2LogArgument : Rat := ((16221899840890699980281610881139594310481 : Rat) / 97709378136278240986551522360162025000000)
def q11EdgeS000G021082E2AtanArgument : Rat := ((126817247062686338441 : Rat) / 11801935787500000000)
theorem q11EdgeS000G021082E2U_exact : q11EdgeS000G021082X - 2 = q11EdgeS000G021082E2U := by
  have hBridge1 : q11EdgeS000G021082X = N3.frac (751987233982334428441) (312584993459824045000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751987233982334428441 : Int) * 1 - (2 : Int) * 312584993459824045000) * (312584993459824045000 : Int) = (126817247062686338441 : Int) * 312584993459824045000 * 1 := rfl
  have hBridge7 : (q11EdgeS000G021082X - (2 : Rat)) = N3.frac (126817247062686338441) (312584993459824045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G021082E2U = N3.frac (126817247062686338441) (312584993459824045000) := rfl
  have hInt9 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (126817247062686338441 : Int) * 312584993459824045000 = (126817247062686338441 : Int) * 312584993459824045000 := rfl
  have hBridge12 : (q11EdgeS000G021082X - (2 : Rat)) = q11EdgeS000G021082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G021082E2LogArgument_exact : q11EdgeS000G021082E2U ^ 2 + q11EdgeS000G021082Y ^ 2 = q11EdgeS000G021082E2LogArgument := by
  have hBridge1 : q11EdgeS000G021082E2U = N3.frac (126817247062686338441) (312584993459824045000) := rfl
  have hInt2 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97709378136278240986551522360162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (126817247062686338441 : Int) * (126817247062686338441 : Int) * (97709378136278240986551522360162025000000 : Int) = (16082614152558426735125360881139594310481 : Int) * 312584993459824045000 * 312584993459824045000 := rfl
  have hBridge6 : (q11EdgeS000G021082E2U * q11EdgeS000G021082E2U) = N3.frac (16082614152558426735125360881139594310481) (97709378136278240986551522360162025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082E2U ^ 2) = (q11EdgeS000G021082E2U * q11EdgeS000G021082E2U) := pow_two q11EdgeS000G021082E2U
  have hBridge8 : (q11EdgeS000G021082E2U ^ 2) = N3.frac (16082614152558426735125360881139594310481) (97709378136278240986551522360162025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((16082614152558426735125360881139594310481 : Int) * 3908375125451129639462060894406481 + (5571427533290929806250000000000 : Int) * 97709378136278240986551522360162025000000) * (97709378136278240986551522360162025000000 : Int) = (16221899840890699980281610881139594310481 : Int) * 97709378136278240986551522360162025000000 * 3908375125451129639462060894406481 := rfl
  have hBridge21 : ((q11EdgeS000G021082E2U ^ 2) + (q11EdgeS000G021082Y ^ 2)) = N3.frac (16221899840890699980281610881139594310481) (97709378136278240986551522360162025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G021082E2LogArgument = N3.frac (16221899840890699980281610881139594310481) (97709378136278240986551522360162025000000) := rfl
  have hInt23 : (97709378136278240986551522360162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97709378136278240986551522360162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16221899840890699980281610881139594310481 : Int) * 97709378136278240986551522360162025000000 = (16221899840890699980281610881139594310481 : Int) * 97709378136278240986551522360162025000000 := rfl
  have hBridge26 : ((q11EdgeS000G021082E2U ^ 2) + (q11EdgeS000G021082Y ^ 2)) = q11EdgeS000G021082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G021082E2AtanArgument_exact : q11EdgeS000G021082E2U / q11EdgeS000G021082Y = q11EdgeS000G021082E2AtanArgument := by
  have hBridge1 : q11EdgeS000G021082E2U = N3.frac (126817247062686338441) (312584993459824045000) := rfl
  have hBridge2 : q11EdgeS000G021082Y = N3.frac (2360387157500000) (62516998691964809) := rfl
  have hInt3 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62516998691964809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11801935787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2360387157500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (126817247062686338441 : Int) * 62516998691964809 * (11801935787500000000 : Int) = (126817247062686338441 : Int) * 312584993459824045000 * (2360387157500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G021082E2U / q11EdgeS000G021082Y) = N3.frac (126817247062686338441) (11801935787500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G021082E2AtanArgument = N3.frac (126817247062686338441) (11801935787500000000) := rfl
  have hInt10 : (11801935787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (11801935787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (126817247062686338441 : Int) * 11801935787500000000 = (126817247062686338441 : Int) * 11801935787500000000 := rfl
  have hBridge13 : (q11EdgeS000G021082E2U / q11EdgeS000G021082Y) = q11EdgeS000G021082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G021082E2LogK : Int := -3
def q11EdgeS000G021082E2LogDown : Rat := ((730172183669 : Rat) / 549755813888)
def q11EdgeS000G021082E2LogUp : Rat := ((1460344367339 : Rat) / 1099511627776)
def q11EdgeS000G021082E2LogY : Rat := ((180416369781 : Rat) / 1279927997557)
theorem q11EdgeS000G021082E2LogK_exact : logRed q11EdgeS000G021082E2LogArgument = q11EdgeS000G021082E2LogK := by
  have hBridge1 : q11EdgeS000G021082E2LogArgument = N3.frac (16221899840890699980281610881139594310481) (97709378136278240986551522360162025000000) := rfl
  have hInt2 : (97709378136278240986551522360162025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (41609355415953508024643235754262697287921 : Int) * 16221899840890699980281610881139594310481 + (-6908065621502592778790148432553327916109 : Int) * 97709378136278240986551522360162025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G021082E2LogArgument.num = (16221899840890699980281610881139594310481 : Int) ∧ q11EdgeS000G021082E2LogArgument.den = (97709378136278240986551522360162025000000 : Nat) := N3.canonical hInt2 (41609355415953508024643235754262697287921) (-6908065621502592778790148432553327916109) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 16221899840890699980281610881139594310481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (16221899840890699980281610881139594310481 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 16221899840890699980281610881139594310481 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97709378136278240986551522360162025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97709378136278240986551522360162025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97709378136278240986551522360162025000000 = 136 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (97709378136278240986551522360162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12213672267034780123318940295020253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16221899840890699980281610881139594310481 : Int) * 8 * (12213672267034780123318940295020253125000 : Int) = (16221899840890699980281610881139594310481 : Int) * 97709378136278240986551522360162025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G021082E2LogArgument / pow2z (-3 : Int)) = N3.frac (16221899840890699980281610881139594310481) (12213672267034780123318940295020253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (12213672267034780123318940295020253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12213672267034780123318940295020253124999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (16221899840890699980281610881139594310481 : Int) * 3 ≤ (4 : Int) * 12213672267034780123318940295020253125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 188989545467020552430928536662229568557 rfl
  have hBridge43 : (q11EdgeS000G021082E2LogArgument / pow2z (-3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (12213672267034780123318940295020253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12213672267034780123318940295020253124999 rfl
  have hInt46 : (2 : Int) * 12213672267034780123318940295020253125000 ≤ (16221899840890699980281610881139594310481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24238354988602539694206952053378276681443 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G021082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (133 : Int) - 136 = -3 := rfl
  have he : (Nat.log2 q11EdgeS000G021082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G021082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 16221899840890699980281610881139594310481 : Int) - (Nat.log2 97709378136278240986551522360162025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS000G021082E2LogArgument (-3) he hBridge43 hBridge47
theorem q11EdgeS000G021082E2LogDown_exact : rdn (q11EdgeS000G021082E2LogArgument / pow2z q11EdgeS000G021082E2LogK) = q11EdgeS000G021082E2LogDown := by
  have hInt1 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt2 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge3 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge3]
  have hBridge6 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge5
  have hBridge7 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS000G021082E2LogK = pow2z (-3 : Int) := by simp only [q11EdgeS000G021082E2LogK]
  have hBridge9 : pow2z q11EdgeS000G021082E2LogK = N3.frac (1) (8) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS000G021082E2LogArgument = N3.frac (16221899840890699980281610881139594310481) (97709378136278240986551522360162025000000) := rfl
  have hInt11 : (97709378136278240986551522360162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12213672267034780123318940295020253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (16221899840890699980281610881139594310481 : Int) * 8 * (12213672267034780123318940295020253125000 : Int) = (16221899840890699980281610881139594310481 : Int) * 97709378136278240986551522360162025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS000G021082E2LogArgument / pow2z q11EdgeS000G021082E2LogK) = N3.frac (16221899840890699980281610881139594310481) (12213672267034780123318940295020253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (12213672267034780123318940295020253125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (1460344367338 : Int) * 12213672267034780123318940295020253125000 ≤ (16221899840890699980281610881139594310481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 386768589349596877282376476490216270256 rfl
  have hInt19 : (16221899840890699980281610881139594310481 : Int) * 1099511627776 < ((1460344367338 : Int)+1) * 12213672267034780123318940295020253125000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11826903677685183246036563818530036854743 rfl
  have hBridge20 : (rdn (q11EdgeS000G021082E2LogArgument / pow2z q11EdgeS000G021082E2LogK)) = N3.frac (1460344367338) 1099511627776 := root129_rdn_cert (1460344367338 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS000G021082E2LogDown = N3.frac (730172183669) (549755813888) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1460344367338 : Int) * 549755813888 = (730172183669 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS000G021082E2LogArgument / pow2z q11EdgeS000G021082E2LogK)) = q11EdgeS000G021082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS000G021082E2LogUp_exact : rup (q11EdgeS000G021082E2LogArgument / pow2z q11EdgeS000G021082E2LogK) = q11EdgeS000G021082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt10 : (-(-3 : Int)).toNat = 3 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 3 = 8 := rfl
  have hBridge12 : (2 : Rat) ^ 3 = 8 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-3 : Int) = ((1 : Rat) / (8 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS000G021082E2LogK = pow2z (-3 : Int) := by simp only [q11EdgeS000G021082E2LogK]
  have hBridge16 : pow2z q11EdgeS000G021082E2LogK = N3.frac (1) (8) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS000G021082E2LogArgument = N3.frac (16221899840890699980281610881139594310481) (97709378136278240986551522360162025000000) := rfl
  have hInt18 : (97709378136278240986551522360162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12213672267034780123318940295020253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16221899840890699980281610881139594310481 : Int) * 8 * (12213672267034780123318940295020253125000 : Int) = (16221899840890699980281610881139594310481 : Int) * 97709378136278240986551522360162025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G021082E2LogArgument / pow2z q11EdgeS000G021082E2LogK) = N3.frac (16221899840890699980281610881139594310481) (12213672267034780123318940295020253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (12213672267034780123318940295020253125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((1460344367339 : Int)-1) * 12213672267034780123318940295020253125000 < (16221899840890699980281610881139594310481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 386768589349596877282376476490216270255 rfl
  have hInt26 : (16221899840890699980281610881139594310481 : Int) * 1099511627776 ≤ (1460344367339 : Int) * 12213672267034780123318940295020253125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11826903677685183246036563818530036854744 rfl
  have hBridge27 : (rup (q11EdgeS000G021082E2LogArgument / pow2z q11EdgeS000G021082E2LogK)) = N3.frac (1460344367339) 1099511627776 := root129_rup_cert (1460344367339 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS000G021082E2LogUp = N3.frac (1460344367339) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1460344367339 : Int) * 1099511627776 = (1460344367339 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS000G021082E2LogArgument / pow2z q11EdgeS000G021082E2LogK)) = q11EdgeS000G021082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS000G021082E2LogY_exact : logCoordinate q11EdgeS000G021082E2LogDown = q11EdgeS000G021082E2LogY := by
  have hBridge1 : q11EdgeS000G021082E2LogDown = N3.frac (730172183669) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((730172183669 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (180416369781 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G021082E2LogDown - (1 : Rat)) = N3.frac (180416369781) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((730172183669 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1279927997557 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G021082E2LogDown + (1 : Rat)) = N3.frac (1279927997557) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1279927997557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1279927997557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (180416369781 : Int) * 549755813888 * (1279927997557 : Int) = (180416369781 : Int) * 549755813888 * (1279927997557 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G021082E2LogDown - (1 : Rat)) / (q11EdgeS000G021082E2LogDown + (1 : Rat))) = N3.frac (180416369781) (1279927997557) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G021082E2LogDown = ((q11EdgeS000G021082E2LogDown - (1 : Rat)) / (q11EdgeS000G021082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G021082E2LogDown = N3.frac (180416369781) (1279927997557) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G021082E2LogY = N3.frac (180416369781) (1279927997557) := rfl
  have hInt23 : (1279927997557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1279927997557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (180416369781 : Int) * 1279927997557 = (180416369781 : Int) * 1279927997557 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G021082E2LogDown = q11EdgeS000G021082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G021082E2LogH0 : Rat := ((4573172209320899445135649384216077105123434067077498168246669436203646669936409635801523138864472130729769696181778360237868 : Rat) / 4542721581398801336081162047484656913915851402741308746830929770073001173601435927297870357983259329968232591149547235755865)
def q11EdgeS000G021082E2LogH1 : Rat := ((2806503753487554172131534679128138781830801396625834682413693789078116637311961146403426884231264769 : Rat) / 8318907528156105795060095629686484161071567713163793135110835234223691450970344901755992048791061155)
def q11EdgeS000G021082E2LogH2 : Rat := ((343415350124496603485369884010804532164736787172335596025441705991135966048 : Rat) / 1692676496578728296829998734000342027345854325169742902329536803398356765865)
def q11EdgeS000G021082E2LogH3 : Rat := ((29984889960250176035285849520838594870221915645575 : Rat) / 206648797023358795746492677526525646689899733702077)
def q11EdgeS000G021082E2LogH4 : Rat := ((18313323066597580547542388 : Rat) / 162183352214096907998856651)
def q11EdgeS000G021082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G021082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G021082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G021082E2LogP1 : Rat := ((32550066484954529987961 : Rat) / 1638215678930271797968249)
def q11EdgeS000G021082E2LogP2 : Rat := ((1059506828174960151395115666696164826804937521 : Rat) / 2683750610692971373331073734110722684284412126001)
def q11EdgeS000G021082E2LogP3 : Rat := ((34487017698358248351904162312742984235008754308791134826015487184681 : Rat) / 4396562328775917654103892815585303967132089156285046499557238450385342249)
def q11EdgeS000G021082E2LogP4 : Rat := ((1122554718949364534092688604004919465397907183731903023301711889476956627143597104713625441 : Rat) / 7202517340394896792259823056005613992269755595812807909186870332661204719454844070784408700252001)
def q11EdgeS000G021082E2LogP5 : Rat := ((36539230734801262356632999345965371689006554018625685540473532001372000751841614745232714795404350792550393315801 : Rat) / 11799276834802081392418602720739368607573640007120282459301116285903899152211521889085377553203270986930474262726096716249)
def q11EdgeS000G021082E2LogP6 : Rat := ((1189354389726875053708924697240505864993134352330233754895939811275673775968051309508377448113567859296174055889811905453901343401071761 : Rat) / 19329760310811520239928667708254485640127387868158569170784932944284733174813456107284596030300820372098933770974672396576330037253036748864378001)
theorem q11EdgeS000G021082E2LogH6_exact : hsum (q11EdgeS000G021082E2LogY ^ 2) 6 0 = q11EdgeS000G021082E2LogH6 := by
  have hBridge1 : q11EdgeS000G021082E2LogY = N3.frac (180416369781) (1279927997557) := rfl
  have hInt2 : (1279927997557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1279927997557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1638215678930271797968249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (180416369781 : Int) * (180416369781 : Int) * (1638215678930271797968249 : Int) = (32550066484954529987961 : Int) * 1279927997557 * 1279927997557 := rfl
  have hBridge6 : (q11EdgeS000G021082E2LogY * q11EdgeS000G021082E2LogY) = N3.frac (32550066484954529987961) (1638215678930271797968249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082E2LogY ^ 2) = (q11EdgeS000G021082E2LogY * q11EdgeS000G021082E2LogY) := pow_two q11EdgeS000G021082E2LogY
  have hBridge8 : (q11EdgeS000G021082E2LogY ^ 2) = N3.frac (32550066484954529987961) (1638215678930271797968249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G021082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G021082E2LogH5_exact : hsum (q11EdgeS000G021082E2LogY ^ 2) 5 1 = q11EdgeS000G021082E2LogH5 := by
  have hBridge1 : q11EdgeS000G021082E2LogY = N3.frac (180416369781) (1279927997557) := rfl
  have hInt2 : (1279927997557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1279927997557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1638215678930271797968249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (180416369781 : Int) * (180416369781 : Int) * (1638215678930271797968249 : Int) = (32550066484954529987961 : Int) * 1279927997557 * 1279927997557 := rfl
  have hBridge6 : (q11EdgeS000G021082E2LogY * q11EdgeS000G021082E2LogY) = N3.frac (32550066484954529987961) (1638215678930271797968249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082E2LogY ^ 2) = (q11EdgeS000G021082E2LogY * q11EdgeS000G021082E2LogY) := pow_two q11EdgeS000G021082E2LogY
  have hBridge8 : (q11EdgeS000G021082E2LogY ^ 2) = N3.frac (32550066484954529987961) (1638215678930271797968249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1638215678930271797968249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32550066484954529987961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1638215678930271797968249 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G021082E2LogY ^ 2) * q11EdgeS000G021082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G021082E2LogY ^ 2) * q11EdgeS000G021082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G021082E2LogY ^ 2) * q11EdgeS000G021082E2LogH6)) = q11EdgeS000G021082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082E2LogY ^ 2) 5 0 q11EdgeS000G021082E2LogH6 q11EdgeS000G021082E2LogH5 q11EdgeS000G021082E2LogH6_exact hBridge32
theorem q11EdgeS000G021082E2LogH4_exact : hsum (q11EdgeS000G021082E2LogY ^ 2) 4 2 = q11EdgeS000G021082E2LogH4 := by
  have hBridge1 : q11EdgeS000G021082E2LogY = N3.frac (180416369781) (1279927997557) := rfl
  have hInt2 : (1279927997557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1279927997557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1638215678930271797968249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (180416369781 : Int) * (180416369781 : Int) * (1638215678930271797968249 : Int) = (32550066484954529987961 : Int) * 1279927997557 * 1279927997557 := rfl
  have hBridge6 : (q11EdgeS000G021082E2LogY * q11EdgeS000G021082E2LogY) = N3.frac (32550066484954529987961) (1638215678930271797968249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082E2LogY ^ 2) = (q11EdgeS000G021082E2LogY * q11EdgeS000G021082E2LogY) := pow_two q11EdgeS000G021082E2LogY
  have hBridge8 : (q11EdgeS000G021082E2LogY ^ 2) = N3.frac (32550066484954529987961) (1638215678930271797968249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082E2LogH4 = N3.frac (18313323066597580547542388) (162183352214096907998856651) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1638215678930271797968249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18020372468232989777650739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32550066484954529987961 : Int) * (1 : Int) * (18020372468232989777650739 : Int) = (32550066484954529987961 : Int) * 1638215678930271797968249 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G021082E2LogY ^ 2) * q11EdgeS000G021082E2LogH5) = N3.frac (32550066484954529987961) (18020372468232989777650739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18020372468232989777650739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (162183352214096907998856651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18020372468232989777650739 + (32550066484954529987961 : Int) * 9) * (162183352214096907998856651 : Int) = (18313323066597580547542388 : Int) * 9 * 18020372468232989777650739 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G021082E2LogY ^ 2) * q11EdgeS000G021082E2LogH5)) = N3.frac (18313323066597580547542388) (162183352214096907998856651) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (162183352214096907998856651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (162183352214096907998856651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18313323066597580547542388 : Int) * 162183352214096907998856651 = (18313323066597580547542388 : Int) * 162183352214096907998856651 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G021082E2LogY ^ 2) * q11EdgeS000G021082E2LogH5)) = q11EdgeS000G021082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082E2LogY ^ 2) 4 1 q11EdgeS000G021082E2LogH5 q11EdgeS000G021082E2LogH4 q11EdgeS000G021082E2LogH5_exact hBridge32
theorem q11EdgeS000G021082E2LogH3_exact : hsum (q11EdgeS000G021082E2LogY ^ 2) 3 3 = q11EdgeS000G021082E2LogH3 := by
  have hBridge1 : q11EdgeS000G021082E2LogY = N3.frac (180416369781) (1279927997557) := rfl
  have hInt2 : (1279927997557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1279927997557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1638215678930271797968249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (180416369781 : Int) * (180416369781 : Int) * (1638215678930271797968249 : Int) = (32550066484954529987961 : Int) * 1279927997557 * 1279927997557 := rfl
  have hBridge6 : (q11EdgeS000G021082E2LogY * q11EdgeS000G021082E2LogY) = N3.frac (32550066484954529987961) (1638215678930271797968249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082E2LogY ^ 2) = (q11EdgeS000G021082E2LogY * q11EdgeS000G021082E2LogY) := pow_two q11EdgeS000G021082E2LogY
  have hBridge8 : (q11EdgeS000G021082E2LogY ^ 2) = N3.frac (32550066484954529987961) (1638215678930271797968249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082E2LogH3 = N3.frac (29984889960250176035285849520838594870221915645575) (206648797023358795746492677526525646689899733702077) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082E2LogH4 = N3.frac (18313323066597580547542388) (162183352214096907998856651) := rfl
  have hInt19 : (1638215678930271797968249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (162183352214096907998856651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29521256717622685106641811075217949527128533386011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32550066484954529987961 : Int) * (18313323066597580547542388 : Int) * (29521256717622685106641811075217949527128533386011 : Int) = (66233320375355846949148349374377906156197465652 : Int) * 1638215678930271797968249 * 162183352214096907998856651 := rfl
  have hBridge23 : ((q11EdgeS000G021082E2LogY ^ 2) * q11EdgeS000G021082E2LogH4) = N3.frac (66233320375355846949148349374377906156197465652) (29521256717622685106641811075217949527128533386011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29521256717622685106641811075217949527128533386011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (206648797023358795746492677526525646689899733702077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 29521256717622685106641811075217949527128533386011 + (66233320375355846949148349374377906156197465652 : Int) * 7) * (206648797023358795746492677526525646689899733702077 : Int) = (29984889960250176035285849520838594870221915645575 : Int) * 7 * 29521256717622685106641811075217949527128533386011 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G021082E2LogY ^ 2) * q11EdgeS000G021082E2LogH4)) = N3.frac (29984889960250176035285849520838594870221915645575) (206648797023358795746492677526525646689899733702077) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (206648797023358795746492677526525646689899733702077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (206648797023358795746492677526525646689899733702077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (29984889960250176035285849520838594870221915645575 : Int) * 206648797023358795746492677526525646689899733702077 = (29984889960250176035285849520838594870221915645575 : Int) * 206648797023358795746492677526525646689899733702077 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G021082E2LogY ^ 2) * q11EdgeS000G021082E2LogH4)) = q11EdgeS000G021082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082E2LogY ^ 2) 3 2 q11EdgeS000G021082E2LogH4 q11EdgeS000G021082E2LogH3 q11EdgeS000G021082E2LogH4_exact hBridge32
theorem q11EdgeS000G021082E2LogH2_exact : hsum (q11EdgeS000G021082E2LogY ^ 2) 2 4 = q11EdgeS000G021082E2LogH2 := by
  have hBridge1 : q11EdgeS000G021082E2LogY = N3.frac (180416369781) (1279927997557) := rfl
  have hInt2 : (1279927997557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1279927997557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1638215678930271797968249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (180416369781 : Int) * (180416369781 : Int) * (1638215678930271797968249 : Int) = (32550066484954529987961 : Int) * 1279927997557 * 1279927997557 := rfl
  have hBridge6 : (q11EdgeS000G021082E2LogY * q11EdgeS000G021082E2LogY) = N3.frac (32550066484954529987961) (1638215678930271797968249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082E2LogY ^ 2) = (q11EdgeS000G021082E2LogY * q11EdgeS000G021082E2LogY) := pow_two q11EdgeS000G021082E2LogY
  have hBridge8 : (q11EdgeS000G021082E2LogY ^ 2) = N3.frac (32550066484954529987961) (1638215678930271797968249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082E2LogH2 = N3.frac (343415350124496603485369884010804532164736787172335596025441705991135966048) (1692676496578728296829998734000342027345854325169742902329536803398356765865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082E2LogH3 = N3.frac (29984889960250176035285849520838594870221915645575) (206648797023358795746492677526525646689899733702077) := rfl
  have hInt19 : (1638215678930271797968249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (206648797023358795746492677526525646689899733702077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (338535299315745659365999746800068405469170865033948580465907360679671353173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32550066484954529987961 : Int) * (29984889960250176035285849520838594870221915645575 : Int) * (338535299315745659365999746800068405469170865033948580465907360679671353173 : Int) = (976010161750188823874027442147225339113184427677403111906869062292922575 : Int) * 1638215678930271797968249 * 206648797023358795746492677526525646689899733702077 := rfl
  have hBridge23 : ((q11EdgeS000G021082E2LogY ^ 2) * q11EdgeS000G021082E2LogH3) = N3.frac (976010161750188823874027442147225339113184427677403111906869062292922575) (338535299315745659365999746800068405469170865033948580465907360679671353173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (338535299315745659365999746800068405469170865033948580465907360679671353173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1692676496578728296829998734000342027345854325169742902329536803398356765865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 338535299315745659365999746800068405469170865033948580465907360679671353173 + (976010161750188823874027442147225339113184427677403111906869062292922575 : Int) * 5) * (1692676496578728296829998734000342027345854325169742902329536803398356765865 : Int) = (343415350124496603485369884010804532164736787172335596025441705991135966048 : Int) * 5 * 338535299315745659365999746800068405469170865033948580465907360679671353173 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G021082E2LogY ^ 2) * q11EdgeS000G021082E2LogH3)) = N3.frac (343415350124496603485369884010804532164736787172335596025441705991135966048) (1692676496578728296829998734000342027345854325169742902329536803398356765865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1692676496578728296829998734000342027345854325169742902329536803398356765865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1692676496578728296829998734000342027345854325169742902329536803398356765865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (343415350124496603485369884010804532164736787172335596025441705991135966048 : Int) * 1692676496578728296829998734000342027345854325169742902329536803398356765865 = (343415350124496603485369884010804532164736787172335596025441705991135966048 : Int) * 1692676496578728296829998734000342027345854325169742902329536803398356765865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G021082E2LogY ^ 2) * q11EdgeS000G021082E2LogH3)) = q11EdgeS000G021082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082E2LogY ^ 2) 2 3 q11EdgeS000G021082E2LogH3 q11EdgeS000G021082E2LogH2 q11EdgeS000G021082E2LogH3_exact hBridge32
theorem q11EdgeS000G021082E2LogH1_exact : hsum (q11EdgeS000G021082E2LogY ^ 2) 1 5 = q11EdgeS000G021082E2LogH1 := by
  have hBridge1 : q11EdgeS000G021082E2LogY = N3.frac (180416369781) (1279927997557) := rfl
  have hInt2 : (1279927997557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1279927997557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1638215678930271797968249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (180416369781 : Int) * (180416369781 : Int) * (1638215678930271797968249 : Int) = (32550066484954529987961 : Int) * 1279927997557 * 1279927997557 := rfl
  have hBridge6 : (q11EdgeS000G021082E2LogY * q11EdgeS000G021082E2LogY) = N3.frac (32550066484954529987961) (1638215678930271797968249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082E2LogY ^ 2) = (q11EdgeS000G021082E2LogY * q11EdgeS000G021082E2LogY) := pow_two q11EdgeS000G021082E2LogY
  have hBridge8 : (q11EdgeS000G021082E2LogY ^ 2) = N3.frac (32550066484954529987961) (1638215678930271797968249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082E2LogH1 = N3.frac (2806503753487554172131534679128138781830801396625834682413693789078116637311961146403426884231264769) (8318907528156105795060095629686484161071567713163793135110835234223691450970344901755992048791061155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082E2LogH2 = N3.frac (343415350124496603485369884010804532164736787172335596025441705991135966048) (1692676496578728296829998734000342027345854325169742902329536803398356765865) := rfl
  have hInt19 : (1638215678930271797968249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1692676496578728296829998734000342027345854325169742902329536803398356765865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2772969176052035265020031876562161387023855904387931045036945078074563816990114967251997349597020385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32550066484954529987961 : Int) * (343415350124496603485369884010804532164736787172335596025441705991135966048 : Int) * (2772969176052035265020031876562161387023855904387931045036945078074563816990114967251997349597020385 : Int) = (11178192478506302370500934188659131602315164079301212458916237001184273440615393050476511544748128 : Int) * 1638215678930271797968249 * 1692676496578728296829998734000342027345854325169742902329536803398356765865 := rfl
  have hBridge23 : ((q11EdgeS000G021082E2LogY ^ 2) * q11EdgeS000G021082E2LogH2) = N3.frac (11178192478506302370500934188659131602315164079301212458916237001184273440615393050476511544748128) (2772969176052035265020031876562161387023855904387931045036945078074563816990114967251997349597020385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2772969176052035265020031876562161387023855904387931045036945078074563816990114967251997349597020385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8318907528156105795060095629686484161071567713163793135110835234223691450970344901755992048791061155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2772969176052035265020031876562161387023855904387931045036945078074563816990114967251997349597020385 + (11178192478506302370500934188659131602315164079301212458916237001184273440615393050476511544748128 : Int) * 3) * (8318907528156105795060095629686484161071567713163793135110835234223691450970344901755992048791061155 : Int) = (2806503753487554172131534679128138781830801396625834682413693789078116637311961146403426884231264769 : Int) * 3 * 2772969176052035265020031876562161387023855904387931045036945078074563816990114967251997349597020385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G021082E2LogY ^ 2) * q11EdgeS000G021082E2LogH2)) = N3.frac (2806503753487554172131534679128138781830801396625834682413693789078116637311961146403426884231264769) (8318907528156105795060095629686484161071567713163793135110835234223691450970344901755992048791061155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8318907528156105795060095629686484161071567713163793135110835234223691450970344901755992048791061155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8318907528156105795060095629686484161071567713163793135110835234223691450970344901755992048791061155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2806503753487554172131534679128138781830801396625834682413693789078116637311961146403426884231264769 : Int) * 8318907528156105795060095629686484161071567713163793135110835234223691450970344901755992048791061155 = (2806503753487554172131534679128138781830801396625834682413693789078116637311961146403426884231264769 : Int) * 8318907528156105795060095629686484161071567713163793135110835234223691450970344901755992048791061155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G021082E2LogY ^ 2) * q11EdgeS000G021082E2LogH2)) = q11EdgeS000G021082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082E2LogY ^ 2) 1 4 q11EdgeS000G021082E2LogH2 q11EdgeS000G021082E2LogH1 q11EdgeS000G021082E2LogH2_exact hBridge32
theorem q11EdgeS000G021082E2LogH0_exact : hsum (q11EdgeS000G021082E2LogY ^ 2) 0 6 = q11EdgeS000G021082E2LogH0 := by
  have hBridge1 : q11EdgeS000G021082E2LogY = N3.frac (180416369781) (1279927997557) := rfl
  have hInt2 : (1279927997557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1279927997557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1638215678930271797968249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (180416369781 : Int) * (180416369781 : Int) * (1638215678930271797968249 : Int) = (32550066484954529987961 : Int) * 1279927997557 * 1279927997557 := rfl
  have hBridge6 : (q11EdgeS000G021082E2LogY * q11EdgeS000G021082E2LogY) = N3.frac (32550066484954529987961) (1638215678930271797968249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082E2LogY ^ 2) = (q11EdgeS000G021082E2LogY * q11EdgeS000G021082E2LogY) := pow_two q11EdgeS000G021082E2LogY
  have hBridge8 : (q11EdgeS000G021082E2LogY ^ 2) = N3.frac (32550066484954529987961) (1638215678930271797968249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082E2LogH0 = N3.frac (4573172209320899445135649384216077105123434067077498168246669436203646669936409635801523138864472130729769696181778360237868) (4542721581398801336081162047484656913915851402741308746830929770073001173601435927297870357983259329968232591149547235755865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082E2LogH1 = N3.frac (2806503753487554172131534679128138781830801396625834682413693789078116637311961146403426884231264769) (8318907528156105795060095629686484161071567713163793135110835234223691450970344901755992048791061155) := rfl
  have hInt19 : (1638215678930271797968249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8318907528156105795060095629686484161071567713163793135110835234223691450970344901755992048791061155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4542721581398801336081162047484656913915851402741308746830929770073001173601435927297870357983259329968232591149547235755865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32550066484954529987961 : Int) * (2806503753487554172131534679128138781830801396625834682413693789078116637311961146403426884231264769 : Int) * (4542721581398801336081162047484656913915851402741308746830929770073001173601435927297870357983259329968232591149547235755865 : Int) = (30450627922098109054487336731420191207582664336189421415739666130645496334973708503652780881212800761537105032231124482003 : Int) * 1638215678930271797968249 * 8318907528156105795060095629686484161071567713163793135110835234223691450970344901755992048791061155 := rfl
  have hBridge23 : ((q11EdgeS000G021082E2LogY ^ 2) * q11EdgeS000G021082E2LogH1) = N3.frac (30450627922098109054487336731420191207582664336189421415739666130645496334973708503652780881212800761537105032231124482003) (4542721581398801336081162047484656913915851402741308746830929770073001173601435927297870357983259329968232591149547235755865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4542721581398801336081162047484656913915851402741308746830929770073001173601435927297870357983259329968232591149547235755865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4542721581398801336081162047484656913915851402741308746830929770073001173601435927297870357983259329968232591149547235755865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4542721581398801336081162047484656913915851402741308746830929770073001173601435927297870357983259329968232591149547235755865 + (30450627922098109054487336731420191207582664336189421415739666130645496334973708503652780881212800761537105032231124482003 : Int) * 1) * (4542721581398801336081162047484656913915851402741308746830929770073001173601435927297870357983259329968232591149547235755865 : Int) = (4573172209320899445135649384216077105123434067077498168246669436203646669936409635801523138864472130729769696181778360237868 : Int) * 1 * 4542721581398801336081162047484656913915851402741308746830929770073001173601435927297870357983259329968232591149547235755865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G021082E2LogY ^ 2) * q11EdgeS000G021082E2LogH1)) = N3.frac (4573172209320899445135649384216077105123434067077498168246669436203646669936409635801523138864472130729769696181778360237868) (4542721581398801336081162047484656913915851402741308746830929770073001173601435927297870357983259329968232591149547235755865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4542721581398801336081162047484656913915851402741308746830929770073001173601435927297870357983259329968232591149547235755865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4542721581398801336081162047484656913915851402741308746830929770073001173601435927297870357983259329968232591149547235755865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4573172209320899445135649384216077105123434067077498168246669436203646669936409635801523138864472130729769696181778360237868 : Int) * 4542721581398801336081162047484656913915851402741308746830929770073001173601435927297870357983259329968232591149547235755865 = (4573172209320899445135649384216077105123434067077498168246669436203646669936409635801523138864472130729769696181778360237868 : Int) * 4542721581398801336081162047484656913915851402741308746830929770073001173601435927297870357983259329968232591149547235755865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G021082E2LogY ^ 2) * q11EdgeS000G021082E2LogH1)) = q11EdgeS000G021082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082E2LogY ^ 2) 0 5 q11EdgeS000G021082E2LogH1 q11EdgeS000G021082E2LogH0 q11EdgeS000G021082E2LogH1_exact hBridge32
theorem q11EdgeS000G021082E2LogP0_exact : (q11EdgeS000G021082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G021082E2LogP0 := by
  have hBridge1 : q11EdgeS000G021082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G021082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G021082E2LogP1_exact : (q11EdgeS000G021082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G021082E2LogP1 := by
  have hBridge1 : q11EdgeS000G021082E2LogP1 = N3.frac (32550066484954529987961) (1638215678930271797968249) := rfl
  have hBridge2 : q11EdgeS000G021082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G021082E2LogY = N3.frac (180416369781) (1279927997557) := rfl
  have hInt4 : (1279927997557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1279927997557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1638215678930271797968249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (180416369781 : Int) * (180416369781 : Int) * (1638215678930271797968249 : Int) = (32550066484954529987961 : Int) * 1279927997557 * 1279927997557 := rfl
  have hBridge8 : (q11EdgeS000G021082E2LogY * q11EdgeS000G021082E2LogY) = N3.frac (32550066484954529987961) (1638215678930271797968249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082E2LogY ^ 2) = (q11EdgeS000G021082E2LogY * q11EdgeS000G021082E2LogY) := pow_two q11EdgeS000G021082E2LogY
  have hBridge10 : (q11EdgeS000G021082E2LogY ^ 2) = N3.frac (32550066484954529987961) (1638215678930271797968249) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1638215678930271797968249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1638215678930271797968249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (32550066484954529987961 : Int) * (1638215678930271797968249 : Int) = (32550066484954529987961 : Int) * 1 * 1638215678930271797968249 := rfl
  have hBridge15 : (q11EdgeS000G021082E2LogP0 * (q11EdgeS000G021082E2LogY ^ 2)) = N3.frac (32550066484954529987961) (1638215678930271797968249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1638215678930271797968249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1638215678930271797968249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32550066484954529987961 : Int) * 1638215678930271797968249 = (32550066484954529987961 : Int) * 1638215678930271797968249 := rfl
  have hBridge19 : (q11EdgeS000G021082E2LogP0 * (q11EdgeS000G021082E2LogY ^ 2)) = q11EdgeS000G021082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082E2LogY ^ 2) 0 q11EdgeS000G021082E2LogP0 q11EdgeS000G021082E2LogP1 q11EdgeS000G021082E2LogP0_exact hBridge19
theorem q11EdgeS000G021082E2LogP2_exact : (q11EdgeS000G021082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G021082E2LogP2 := by
  have hBridge1 : q11EdgeS000G021082E2LogP2 = N3.frac (1059506828174960151395115666696164826804937521) (2683750610692971373331073734110722684284412126001) := rfl
  have hBridge2 : q11EdgeS000G021082E2LogP1 = N3.frac (32550066484954529987961) (1638215678930271797968249) := rfl
  have hBridge3 : q11EdgeS000G021082E2LogY = N3.frac (180416369781) (1279927997557) := rfl
  have hInt4 : (1279927997557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1279927997557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1638215678930271797968249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (180416369781 : Int) * (180416369781 : Int) * (1638215678930271797968249 : Int) = (32550066484954529987961 : Int) * 1279927997557 * 1279927997557 := rfl
  have hBridge8 : (q11EdgeS000G021082E2LogY * q11EdgeS000G021082E2LogY) = N3.frac (32550066484954529987961) (1638215678930271797968249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082E2LogY ^ 2) = (q11EdgeS000G021082E2LogY * q11EdgeS000G021082E2LogY) := pow_two q11EdgeS000G021082E2LogY
  have hBridge10 : (q11EdgeS000G021082E2LogY ^ 2) = N3.frac (32550066484954529987961) (1638215678930271797968249) := hBridge9.trans hBridge8
  have hInt11 : (1638215678930271797968249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1638215678930271797968249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2683750610692971373331073734110722684284412126001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32550066484954529987961 : Int) * (32550066484954529987961 : Int) * (2683750610692971373331073734110722684284412126001 : Int) = (1059506828174960151395115666696164826804937521 : Int) * 1638215678930271797968249 * 1638215678930271797968249 := rfl
  have hBridge15 : (q11EdgeS000G021082E2LogP1 * (q11EdgeS000G021082E2LogY ^ 2)) = N3.frac (1059506828174960151395115666696164826804937521) (2683750610692971373331073734110722684284412126001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2683750610692971373331073734110722684284412126001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2683750610692971373331073734110722684284412126001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1059506828174960151395115666696164826804937521 : Int) * 2683750610692971373331073734110722684284412126001 = (1059506828174960151395115666696164826804937521 : Int) * 2683750610692971373331073734110722684284412126001 := rfl
  have hBridge19 : (q11EdgeS000G021082E2LogP1 * (q11EdgeS000G021082E2LogY ^ 2)) = q11EdgeS000G021082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082E2LogY ^ 2) 1 q11EdgeS000G021082E2LogP1 q11EdgeS000G021082E2LogP2 q11EdgeS000G021082E2LogP1_exact hBridge19
theorem q11EdgeS000G021082E2LogP3_exact : (q11EdgeS000G021082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G021082E2LogP3 := by
  have hBridge1 : q11EdgeS000G021082E2LogP3 = N3.frac (34487017698358248351904162312742984235008754308791134826015487184681) (4396562328775917654103892815585303967132089156285046499557238450385342249) := rfl
  have hBridge2 : q11EdgeS000G021082E2LogP2 = N3.frac (1059506828174960151395115666696164826804937521) (2683750610692971373331073734110722684284412126001) := rfl
  have hBridge3 : q11EdgeS000G021082E2LogY = N3.frac (180416369781) (1279927997557) := rfl
  have hInt4 : (1279927997557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1279927997557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1638215678930271797968249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (180416369781 : Int) * (180416369781 : Int) * (1638215678930271797968249 : Int) = (32550066484954529987961 : Int) * 1279927997557 * 1279927997557 := rfl
  have hBridge8 : (q11EdgeS000G021082E2LogY * q11EdgeS000G021082E2LogY) = N3.frac (32550066484954529987961) (1638215678930271797968249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082E2LogY ^ 2) = (q11EdgeS000G021082E2LogY * q11EdgeS000G021082E2LogY) := pow_two q11EdgeS000G021082E2LogY
  have hBridge10 : (q11EdgeS000G021082E2LogY ^ 2) = N3.frac (32550066484954529987961) (1638215678930271797968249) := hBridge9.trans hBridge8
  have hInt11 : (2683750610692971373331073734110722684284412126001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1638215678930271797968249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4396562328775917654103892815585303967132089156285046499557238450385342249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1059506828174960151395115666696164826804937521 : Int) * (32550066484954529987961 : Int) * (4396562328775917654103892815585303967132089156285046499557238450385342249 : Int) = (34487017698358248351904162312742984235008754308791134826015487184681 : Int) * 2683750610692971373331073734110722684284412126001 * 1638215678930271797968249 := rfl
  have hBridge15 : (q11EdgeS000G021082E2LogP2 * (q11EdgeS000G021082E2LogY ^ 2)) = N3.frac (34487017698358248351904162312742984235008754308791134826015487184681) (4396562328775917654103892815585303967132089156285046499557238450385342249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4396562328775917654103892815585303967132089156285046499557238450385342249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4396562328775917654103892815585303967132089156285046499557238450385342249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34487017698358248351904162312742984235008754308791134826015487184681 : Int) * 4396562328775917654103892815585303967132089156285046499557238450385342249 = (34487017698358248351904162312742984235008754308791134826015487184681 : Int) * 4396562328775917654103892815585303967132089156285046499557238450385342249 := rfl
  have hBridge19 : (q11EdgeS000G021082E2LogP2 * (q11EdgeS000G021082E2LogY ^ 2)) = q11EdgeS000G021082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082E2LogY ^ 2) 2 q11EdgeS000G021082E2LogP2 q11EdgeS000G021082E2LogP3 q11EdgeS000G021082E2LogP2_exact hBridge19
theorem q11EdgeS000G021082E2LogP4_exact : (q11EdgeS000G021082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G021082E2LogP4 := by
  have hBridge1 : q11EdgeS000G021082E2LogP4 = N3.frac (1122554718949364534092688604004919465397907183731903023301711889476956627143597104713625441) (7202517340394896792259823056005613992269755595812807909186870332661204719454844070784408700252001) := rfl
  have hBridge2 : q11EdgeS000G021082E2LogP3 = N3.frac (34487017698358248351904162312742984235008754308791134826015487184681) (4396562328775917654103892815585303967132089156285046499557238450385342249) := rfl
  have hBridge3 : q11EdgeS000G021082E2LogY = N3.frac (180416369781) (1279927997557) := rfl
  have hInt4 : (1279927997557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1279927997557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1638215678930271797968249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (180416369781 : Int) * (180416369781 : Int) * (1638215678930271797968249 : Int) = (32550066484954529987961 : Int) * 1279927997557 * 1279927997557 := rfl
  have hBridge8 : (q11EdgeS000G021082E2LogY * q11EdgeS000G021082E2LogY) = N3.frac (32550066484954529987961) (1638215678930271797968249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082E2LogY ^ 2) = (q11EdgeS000G021082E2LogY * q11EdgeS000G021082E2LogY) := pow_two q11EdgeS000G021082E2LogY
  have hBridge10 : (q11EdgeS000G021082E2LogY ^ 2) = N3.frac (32550066484954529987961) (1638215678930271797968249) := hBridge9.trans hBridge8
  have hInt11 : (4396562328775917654103892815585303967132089156285046499557238450385342249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1638215678930271797968249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7202517340394896792259823056005613992269755595812807909186870332661204719454844070784408700252001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34487017698358248351904162312742984235008754308791134826015487184681 : Int) * (32550066484954529987961 : Int) * (7202517340394896792259823056005613992269755595812807909186870332661204719454844070784408700252001 : Int) = (1122554718949364534092688604004919465397907183731903023301711889476956627143597104713625441 : Int) * 4396562328775917654103892815585303967132089156285046499557238450385342249 * 1638215678930271797968249 := rfl
  have hBridge15 : (q11EdgeS000G021082E2LogP3 * (q11EdgeS000G021082E2LogY ^ 2)) = N3.frac (1122554718949364534092688604004919465397907183731903023301711889476956627143597104713625441) (7202517340394896792259823056005613992269755595812807909186870332661204719454844070784408700252001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7202517340394896792259823056005613992269755595812807909186870332661204719454844070784408700252001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7202517340394896792259823056005613992269755595812807909186870332661204719454844070784408700252001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1122554718949364534092688604004919465397907183731903023301711889476956627143597104713625441 : Int) * 7202517340394896792259823056005613992269755595812807909186870332661204719454844070784408700252001 = (1122554718949364534092688604004919465397907183731903023301711889476956627143597104713625441 : Int) * 7202517340394896792259823056005613992269755595812807909186870332661204719454844070784408700252001 := rfl
  have hBridge19 : (q11EdgeS000G021082E2LogP3 * (q11EdgeS000G021082E2LogY ^ 2)) = q11EdgeS000G021082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082E2LogY ^ 2) 3 q11EdgeS000G021082E2LogP3 q11EdgeS000G021082E2LogP4 q11EdgeS000G021082E2LogP3_exact hBridge19
theorem q11EdgeS000G021082E2LogP5_exact : (q11EdgeS000G021082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G021082E2LogP5 := by
  have hBridge1 : q11EdgeS000G021082E2LogP5 = N3.frac (36539230734801262356632999345965371689006554018625685540473532001372000751841614745232714795404350792550393315801) (11799276834802081392418602720739368607573640007120282459301116285903899152211521889085377553203270986930474262726096716249) := rfl
  have hBridge2 : q11EdgeS000G021082E2LogP4 = N3.frac (1122554718949364534092688604004919465397907183731903023301711889476956627143597104713625441) (7202517340394896792259823056005613992269755595812807909186870332661204719454844070784408700252001) := rfl
  have hBridge3 : q11EdgeS000G021082E2LogY = N3.frac (180416369781) (1279927997557) := rfl
  have hInt4 : (1279927997557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1279927997557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1638215678930271797968249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (180416369781 : Int) * (180416369781 : Int) * (1638215678930271797968249 : Int) = (32550066484954529987961 : Int) * 1279927997557 * 1279927997557 := rfl
  have hBridge8 : (q11EdgeS000G021082E2LogY * q11EdgeS000G021082E2LogY) = N3.frac (32550066484954529987961) (1638215678930271797968249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082E2LogY ^ 2) = (q11EdgeS000G021082E2LogY * q11EdgeS000G021082E2LogY) := pow_two q11EdgeS000G021082E2LogY
  have hBridge10 : (q11EdgeS000G021082E2LogY ^ 2) = N3.frac (32550066484954529987961) (1638215678930271797968249) := hBridge9.trans hBridge8
  have hInt11 : (7202517340394896792259823056005613992269755595812807909186870332661204719454844070784408700252001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1638215678930271797968249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11799276834802081392418602720739368607573640007120282459301116285903899152211521889085377553203270986930474262726096716249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1122554718949364534092688604004919465397907183731903023301711889476956627143597104713625441 : Int) * (32550066484954529987961 : Int) * (11799276834802081392418602720739368607573640007120282459301116285903899152211521889085377553203270986930474262726096716249 : Int) = (36539230734801262356632999345965371689006554018625685540473532001372000751841614745232714795404350792550393315801 : Int) * 7202517340394896792259823056005613992269755595812807909186870332661204719454844070784408700252001 * 1638215678930271797968249 := rfl
  have hBridge15 : (q11EdgeS000G021082E2LogP4 * (q11EdgeS000G021082E2LogY ^ 2)) = N3.frac (36539230734801262356632999345965371689006554018625685540473532001372000751841614745232714795404350792550393315801) (11799276834802081392418602720739368607573640007120282459301116285903899152211521889085377553203270986930474262726096716249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11799276834802081392418602720739368607573640007120282459301116285903899152211521889085377553203270986930474262726096716249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11799276834802081392418602720739368607573640007120282459301116285903899152211521889085377553203270986930474262726096716249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36539230734801262356632999345965371689006554018625685540473532001372000751841614745232714795404350792550393315801 : Int) * 11799276834802081392418602720739368607573640007120282459301116285903899152211521889085377553203270986930474262726096716249 = (36539230734801262356632999345965371689006554018625685540473532001372000751841614745232714795404350792550393315801 : Int) * 11799276834802081392418602720739368607573640007120282459301116285903899152211521889085377553203270986930474262726096716249 := rfl
  have hBridge19 : (q11EdgeS000G021082E2LogP4 * (q11EdgeS000G021082E2LogY ^ 2)) = q11EdgeS000G021082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082E2LogY ^ 2) 4 q11EdgeS000G021082E2LogP4 q11EdgeS000G021082E2LogP5 q11EdgeS000G021082E2LogP4_exact hBridge19
theorem q11EdgeS000G021082E2LogP6_exact : (q11EdgeS000G021082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G021082E2LogP6 := by
  have hBridge1 : q11EdgeS000G021082E2LogP6 = N3.frac (1189354389726875053708924697240505864993134352330233754895939811275673775968051309508377448113567859296174055889811905453901343401071761) (19329760310811520239928667708254485640127387868158569170784932944284733174813456107284596030300820372098933770974672396576330037253036748864378001) := rfl
  have hBridge2 : q11EdgeS000G021082E2LogP5 = N3.frac (36539230734801262356632999345965371689006554018625685540473532001372000751841614745232714795404350792550393315801) (11799276834802081392418602720739368607573640007120282459301116285903899152211521889085377553203270986930474262726096716249) := rfl
  have hBridge3 : q11EdgeS000G021082E2LogY = N3.frac (180416369781) (1279927997557) := rfl
  have hInt4 : (1279927997557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1279927997557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1638215678930271797968249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (180416369781 : Int) * (180416369781 : Int) * (1638215678930271797968249 : Int) = (32550066484954529987961 : Int) * 1279927997557 * 1279927997557 := rfl
  have hBridge8 : (q11EdgeS000G021082E2LogY * q11EdgeS000G021082E2LogY) = N3.frac (32550066484954529987961) (1638215678930271797968249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082E2LogY ^ 2) = (q11EdgeS000G021082E2LogY * q11EdgeS000G021082E2LogY) := pow_two q11EdgeS000G021082E2LogY
  have hBridge10 : (q11EdgeS000G021082E2LogY ^ 2) = N3.frac (32550066484954529987961) (1638215678930271797968249) := hBridge9.trans hBridge8
  have hInt11 : (11799276834802081392418602720739368607573640007120282459301116285903899152211521889085377553203270986930474262726096716249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1638215678930271797968249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19329760310811520239928667708254485640127387868158569170784932944284733174813456107284596030300820372098933770974672396576330037253036748864378001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36539230734801262356632999345965371689006554018625685540473532001372000751841614745232714795404350792550393315801 : Int) * (32550066484954529987961 : Int) * (19329760310811520239928667708254485640127387868158569170784932944284733174813456107284596030300820372098933770974672396576330037253036748864378001 : Int) = (1189354389726875053708924697240505864993134352330233754895939811275673775968051309508377448113567859296174055889811905453901343401071761 : Int) * 11799276834802081392418602720739368607573640007120282459301116285903899152211521889085377553203270986930474262726096716249 * 1638215678930271797968249 := rfl
  have hBridge15 : (q11EdgeS000G021082E2LogP5 * (q11EdgeS000G021082E2LogY ^ 2)) = N3.frac (1189354389726875053708924697240505864993134352330233754895939811275673775968051309508377448113567859296174055889811905453901343401071761) (19329760310811520239928667708254485640127387868158569170784932944284733174813456107284596030300820372098933770974672396576330037253036748864378001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19329760310811520239928667708254485640127387868158569170784932944284733174813456107284596030300820372098933770974672396576330037253036748864378001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19329760310811520239928667708254485640127387868158569170784932944284733174813456107284596030300820372098933770974672396576330037253036748864378001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1189354389726875053708924697240505864993134352330233754895939811275673775968051309508377448113567859296174055889811905453901343401071761 : Int) * 19329760310811520239928667708254485640127387868158569170784932944284733174813456107284596030300820372098933770974672396576330037253036748864378001 = (1189354389726875053708924697240505864993134352330233754895939811275673775968051309508377448113567859296174055889811905453901343401071761 : Int) * 19329760310811520239928667708254485640127387868158569170784932944284733174813456107284596030300820372098933770974672396576330037253036748864378001 := rfl
  have hBridge19 : (q11EdgeS000G021082E2LogP5 * (q11EdgeS000G021082E2LogY ^ 2)) = q11EdgeS000G021082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082E2LogY ^ 2) 5 q11EdgeS000G021082E2LogP5 q11EdgeS000G021082E2LogP6 q11EdgeS000G021082E2LogP5_exact hBridge19
def q11EdgeS000G021082E2LogPositive : QI := ⟨((-1974321971003 : Rat) / 1099511627776), ((-987160985481 : Rat) / 549755813888)⟩
theorem q11EdgeS000G021082E2LogPositive_exact : logPos q11EdgeS000G021082E2LogArgument q11EdgeS000G021082E2LogK = q11EdgeS000G021082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G021082E2LogArgument q11EdgeS000G021082E2LogK q11EdgeS000G021082E2LogDown q11EdgeS000G021082E2LogUp q11EdgeS000G021082E2LogY q11EdgeS000G021082E2LogH0 q11EdgeS000G021082E2LogP6 q11EdgeS000G021082E2LogPositive
    q11EdgeS000G021082E2LogDown_exact q11EdgeS000G021082E2LogUp_exact q11EdgeS000G021082E2LogY_exact q11EdgeS000G021082E2LogH0_exact q11EdgeS000G021082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082E2LogDown = N3.frac (730172183669) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G021082E2LogUp = N3.frac (1460344367339) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G021082E2LogY = N3.frac (180416369781) (1279927997557) := rfl
  have hBridge7 : q11EdgeS000G021082E2LogH0 = N3.frac (4573172209320899445135649384216077105123434067077498168246669436203646669936409635801523138864472130729769696181778360237868) (4542721581398801336081162047484656913915851402741308746830929770073001173601435927297870357983259329968232591149547235755865) := rfl
  have hBridge8 : q11EdgeS000G021082E2LogP6 = N3.frac (1189354389726875053708924697240505864993134352330233754895939811275673775968051309508377448113567859296174055889811905453901343401071761) (19329760310811520239928667708254485640127387868158569170784932944284733174813456107284596030300820372098933770974672396576330037253036748864378001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (730172183669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 730172183668 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G021082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1279927997557 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1279927997556 rfl
  have hInt15 : (0 : Int) * 1279927997557 ≤ (180416369781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 180416369781 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G021082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1279927997557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4542721581398801336081162047484656913915851402741308746830929770073001173601435927297870357983259329968232591149547235755865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5814356537138736173130417913066663072509471013511452844816801010242034817836996816446200641164099863134477460812465474188188880768421805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (180416369781 : Int) * (4573172209320899445135649384216077105123434067077498168246669436203646669936409635801523138864472130729769696181778360237868 : Int) * (5814356537138736173130417913066663072509471013511452844816801010242034817836996816446200641164099863134477460812465474188188880768421805 : Int) = (825075128389032129185111041008292711803157490294426667506741265423787906423916536608259134944400416381111102891299748434859020207066908 : Int) * 1279927997557 * 4542721581398801336081162047484656913915851402741308746830929770073001173601435927297870357983259329968232591149547235755865 := rfl
  have hBridge21 : (q11EdgeS000G021082E2LogY * q11EdgeS000G021082E2LogH0) = N3.frac (825075128389032129185111041008292711803157490294426667506741265423787906423916536608259134944400416381111102891299748434859020207066908) (5814356537138736173130417913066663072509471013511452844816801010242034817836996816446200641164099863134477460812465474188188880768421805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (5814356537138736173130417913066663072509471013511452844816801010242034817836996816446200641164099863134477460812465474188188880768421805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5814356537138736173130417913066663072509471013511452844816801010242034817836996816446200641164099863134477460812465474188188880768421805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (825075128389032129185111041008292711803157490294426667506741265423787906423916536608259134944400416381111102891299748434859020207066908 : Int) * (5814356537138736173130417913066663072509471013511452844816801010242034817836996816446200641164099863134477460812465474188188880768421805 : Int) = (1650150256778064258370222082016585423606314980588853335013482530847575812847833073216518269888800832762222205782599496869718040414133816 : Int) * 1 * 5814356537138736173130417913066663072509471013511452844816801010242034817836996816446200641164099863134477460812465474188188880768421805 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G021082E2LogY * q11EdgeS000G021082E2LogH0)) = N3.frac (1650150256778064258370222082016585423606314980588853335013482530847575812847833073216518269888800832762222205782599496869718040414133816) (5814356537138736173130417913066663072509471013511452844816801010242034817836996816446200641164099863134477460812465474188188880768421805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1279927997557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (19329760310811520239928667708254485640127387868158569170784932944284733174813456107284596030300820372098933770974672396576330037253036748864378001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (24740701407873763038338875856345012085131258880485252559713033169284878780085034102415285157774600315194939934578375288714024287085230538891316828588252543557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (180416369781 : Int) * (1189354389726875053708924697240505864993134352330233754895939811275673775968051309508377448113567859296174055889811905453901343401071761 : Int) * (24740701407873763038338875856345012085131258880485252559713033169284878780085034102415285157774600315194939934578375288714024287085230538891316828588252543557 : Int) = (214579001377619477283533593717226576430100590336225392149473996166631313294976496298244706996178599786015116865954865724907275420140427024292854341 : Int) * 1279927997557 * 19329760310811520239928667708254485640127387868158569170784932944284733174813456107284596030300820372098933770974672396576330037253036748864378001 := rfl
  have hBridge31 : (q11EdgeS000G021082E2LogY * q11EdgeS000G021082E2LogP6) = N3.frac (214579001377619477283533593717226576430100590336225392149473996166631313294976496298244706996178599786015116865954865724907275420140427024292854341) (24740701407873763038338875856345012085131258880485252559713033169284878780085034102415285157774600315194939934578375288714024287085230538891316828588252543557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1279927997557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1279927997557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1638215678930271797968249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (180416369781 : Int) * (180416369781 : Int) * (1638215678930271797968249 : Int) = (32550066484954529987961 : Int) * 1279927997557 * 1279927997557 := rfl
  have hBridge36 : (q11EdgeS000G021082E2LogY * q11EdgeS000G021082E2LogY) = N3.frac (32550066484954529987961) (1638215678930271797968249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G021082E2LogY ^ 2) = (q11EdgeS000G021082E2LogY * q11EdgeS000G021082E2LogY) := pow_two q11EdgeS000G021082E2LogY
  have hBridge38 : (q11EdgeS000G021082E2LogY ^ 2) = N3.frac (32550066484954529987961) (1638215678930271797968249) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1638215678930271797968249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1638215678930271797968249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1638215678930271797968249 - (32550066484954529987961 : Int) * 1) * (1638215678930271797968249 : Int) = (1605665612445317267980288 : Int) * 1 * 1638215678930271797968249 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G021082E2LogY ^ 2)) = N3.frac (1605665612445317267980288) (1638215678930271797968249) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (24740701407873763038338875856345012085131258880485252559713033169284878780085034102415285157774600315194939934578375288714024287085230538891316828588252543557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1638215678930271797968249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24249122987481306271475169786314494297192418841896521232360297134905982160548426472330645503545099886821285127551288508560326929903627269153359531575380803584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1605665612445317267980288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (214579001377619477283533593717226576430100590336225392149473996166631313294976496298244706996178599786015116865954865724907275420140427024292854341 : Int) * 1638215678930271797968249 * (24249122987481306271475169786314494297192418841896521232360297134905982160548426472330645503545099886821285127551288508560326929903627269153359531575380803584 : Int) = (214579001377619477283533593717226576430100590336225392149473996166631313294976496298244706996178599786015116865954865724907275420140427024292854341 : Int) * 24740701407873763038338875856345012085131258880485252559713033169284878780085034102415285157774600315194939934578375288714024287085230538891316828588252543557 * (1605665612445317267980288 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G021082E2LogY * q11EdgeS000G021082E2LogP6) / ((1 : Rat) - (q11EdgeS000G021082E2LogY ^ 2))) = N3.frac (214579001377619477283533593717226576430100590336225392149473996166631313294976496298244706996178599786015116865954865724907275420140427024292854341) (24249122987481306271475169786314494297192418841896521232360297134905982160548426472330645503545099886821285127551288508560326929903627269153359531575380803584) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (24249122987481306271475169786314494297192418841896521232360297134905982160548426472330645503545099886821285127551288508560326929903627269153359531575380803584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (12124561493740653135737584893157247148596209420948260616180148567452991080274213236165322751772549943410642563775644254280163464951813634576679765787690401792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (214579001377619477283533593717226576430100590336225392149473996166631313294976496298244706996178599786015116865954865724907275420140427024292854341 : Int) * (12124561493740653135737584893157247148596209420948260616180148567452991080274213236165322751772549943410642563775644254280163464951813634576679765787690401792 : Int) = (214579001377619477283533593717226576430100590336225392149473996166631313294976496298244706996178599786015116865954865724907275420140427024292854341 : Int) * 1 * 24249122987481306271475169786314494297192418841896521232360297134905982160548426472330645503545099886821285127551288508560326929903627269153359531575380803584 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G021082E2LogY * q11EdgeS000G021082E2LogP6) / ((1 : Rat) - (q11EdgeS000G021082E2LogY ^ 2)))) = N3.frac (214579001377619477283533593717226576430100590336225392149473996166631313294976496298244706996178599786015116865954865724907275420140427024292854341) (12124561493740653135737584893157247148596209420948260616180148567452991080274213236165322751772549943410642563775644254280163464951813634576679765787690401792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-3 : Rat) = N3.frac (-3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-3 : Int)
  have hBridge60 : (q11EdgeS000G021082E2LogK : Rat) = (-3 : Rat) := by simp only [q11EdgeS000G021082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge61 : (q11EdgeS000G021082E2LogK : Rat) = N3.frac (-3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (-3 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hBridge65 : (q11EdgeS000G021082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1460344367339 : Int) * 549755813888 - (730172183669 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS000G021082E2LogUp - q11EdgeS000G021082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1460344367338 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (730172183669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1460344367338 : Int) = (1 : Int) * 1099511627776 * (730172183669 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G021082E2LogUp - q11EdgeS000G021082E2LogDown) / q11EdgeS000G021082E2LogDown) = N3.frac (1) (1460344367338) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (5814356537138736173130417913066663072509471013511452844816801010242034817836996816446200641164099863134477460812465474188188880768421805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (12124561493740653135737584893157247148596209420948260616180148567452991080274213236165322751772549943410642563775644254280163464951813634576679765787690401792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4667956175090151457258970183865540152209540627065080337229357198469401565905572095923649259432431728213097387053623037897862934006448249312021709828260804689920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1650150256778064258370222082016585423606314980588853335013482530847575812847833073216518269888800832762222205782599496869718040414133816 : Int) * 12124561493740653135737584893157247148596209420948260616180148567452991080274213236165322751772549943410642563775644254280163464951813634576679765787690401792 - (214579001377619477283533593717226576430100590336225392149473996166631313294976496298244706996178599786015116865954865724907275420140427024292854341 : Int) * 5814356537138736173130417913066663072509471013511452844816801010242034817836996816446200641164099863134477460812465474188188880768421805) * (4667956175090151457258970183865540152209540627065080337229357198469401565905572095923649259432431728213097387053623037897862934006448249312021709828260804689920 : Int) = (1324794761255561134317980030196509094319376230184533909408472210846556013033694830447559311821250769787964544599212782189027370392316546724633520353092892188219 : Int) * 5814356537138736173130417913066663072509471013511452844816801010242034817836996816446200641164099863134477460812465474188188880768421805 * 12124561493740653135737584893157247148596209420948260616180148567452991080274213236165322751772549943410642563775644254280163464951813634576679765787690401792 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G021082E2LogY * q11EdgeS000G021082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G021082E2LogY * q11EdgeS000G021082E2LogP6) / ((1 : Rat) - (q11EdgeS000G021082E2LogY ^ 2))))) = N3.frac (1324794761255561134317980030196509094319376230184533909408472210846556013033694830447559311821250769787964544599212782189027370392316546724633520353092892188219) (4667956175090151457258970183865540152209540627065080337229357198469401565905572095923649259432431728213097387053623037897862934006448249312021709828260804689920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (-3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G021082E2LogK : Rat) * L2.hi) = N3.frac (-1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (4667956175090151457258970183865540152209540627065080337229357198469401565905572095923649259432431728213097387053623037897862934006448249312021709828260804689920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (445170991429343362546822565447381987782434523302562745783744544836940914717251977531781125968211338826474894242632201947962087059635949069215937598062592000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1324794761255561134317980030196509094319376230184533909408472210846556013033694830447559311821250769787964544599212782189027370392316546724633520353092892188219 : Int) * 500000000000000000000 + (-1039720770839917964127 : Int) * 4667956175090151457258970183865540152209540627065080337229357198469401565905572095923649259432431728213097387053623037897862934006448249312021709828260804689920) * (445170991429343362546822565447381987782434523302562745783744544836940914717251977531781125968211338826474894242632201947962087059635949069215937598062592000000000000000000000 : Int) = (-799364778897076944849911979016590677071089175182558494152474986944914114574621543003064106607399775724614977975929170629359042143623978933777120833424768147333544830846477493 : Int) * 4667956175090151457258970183865540152209540627065080337229357198469401565905572095923649259432431728213097387053623037897862934006448249312021709828260804689920 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G021082E2LogY * q11EdgeS000G021082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G021082E2LogY * q11EdgeS000G021082E2LogP6) / ((1 : Rat) - (q11EdgeS000G021082E2LogY ^ 2))))) + ((q11EdgeS000G021082E2LogK : Rat) * L2.hi)) = N3.frac (-799364778897076944849911979016590677071089175182558494152474986944914114574621543003064106607399775724614977975929170629359042143623978933777120833424768147333544830846477493) (445170991429343362546822565447381987782434523302562745783744544836940914717251977531781125968211338826474894242632201947962087059635949069215937598062592000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (5814356537138736173130417913066663072509471013511452844816801010242034817836996816446200641164099863134477460812465474188188880768421805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (12124561493740653135737584893157247148596209420948260616180148567452991080274213236165322751772549943410642563775644254280163464951813634576679765787690401792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4667956175090151457258970183865540152209540627065080337229357198469401565905572095923649259432431728213097387053623037897862934006448249312021709828260804689920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1650150256778064258370222082016585423606314980588853335013482530847575812847833073216518269888800832762222205782599496869718040414133816 : Int) * 12124561493740653135737584893157247148596209420948260616180148567452991080274213236165322751772549943410642563775644254280163464951813634576679765787690401792 + (214579001377619477283533593717226576430100590336225392149473996166631313294976496298244706996178599786015116865954865724907275420140427024292854341 : Int) * 5814356537138736173130417913066663072509471013511452844816801010242034817836996816446200641164099863134477460812465474188188880768421805) * (4667956175090151457258970183865540152209540627065080337229357198469401565905572095923649259432431728213097387053623037897862934006448249312021709828260804689920 : Int) = (1324794761420786965378747027704829961481640694035711363967365762801650990082000941684691213970899194175022066434444422175812617000495148798141649161798390030789 : Int) * 5814356537138736173130417913066663072509471013511452844816801010242034817836996816446200641164099863134477460812465474188188880768421805 * 12124561493740653135737584893157247148596209420948260616180148567452991080274213236165322751772549943410642563775644254280163464951813634576679765787690401792 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G021082E2LogY * q11EdgeS000G021082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G021082E2LogY * q11EdgeS000G021082E2LogP6) / ((1 : Rat) - (q11EdgeS000G021082E2LogY ^ 2))))) = N3.frac (1324794761420786965378747027704829961481640694035711363967365762801650990082000941684691213970899194175022066434444422175812617000495148798141649161798390030789) (4667956175090151457258970183865540152209540627065080337229357198469401565905572095923649259432431728213097387053623037897862934006448249312021709828260804689920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (4667956175090151457258970183865540152209540627065080337229357198469401565905572095923649259432431728213097387053623037897862934006448249312021709828260804689920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1460344367338 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4667956175090151457258970183865540152209540627065080337229357198469401565905572095923649259432431728213097387053623037897862934006448249312021709828260804689920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1324794761420786965378747027704829961481640694035711363967365762801650990082000941684691213970899194175022066434444422175812617000495148798141649161798390030789 : Int) * 1460344367338 + (1 : Int) * 4667956175090151457258970183865540152209540627065080337229357198469401565905572095923649259432431728213097387053623037897862934006448249312021709828260804689920) * (4667956175090151457258970183865540152209540627065080337229357198469401565905572095923649259432431728213097387053623037897862934006448249312021709828260804689920 : Int) = (1324794761423983441689056746908460980858208231823139082962987095805162583483643092159840425975442240152270583590468826239075165582993376432365164682055451058629 : Int) * 4667956175090151457258970183865540152209540627065080337229357198469401565905572095923649259432431728213097387053623037897862934006448249312021709828260804689920 * 1460344367338 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G021082E2LogY * q11EdgeS000G021082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G021082E2LogY * q11EdgeS000G021082E2LogP6) / ((1 : Rat) - (q11EdgeS000G021082E2LogY ^ 2))))) + ((q11EdgeS000G021082E2LogUp - q11EdgeS000G021082E2LogDown) / q11EdgeS000G021082E2LogDown)) = N3.frac (1324794761423983441689056746908460980858208231823139082962987095805162583483643092159840425975442240152270583590468826239075165582993376432365164682055451058629) (4667956175090151457258970183865540152209540627065080337229357198469401565905572095923649259432431728213097387053623037897862934006448249312021709828260804689920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (-3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G021082E2LogK : Rat) * L2.lo) = N3.frac (-2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (4667956175090151457258970183865540152209540627065080337229357198469401565905572095923649259432431728213097387053623037897862934006448249312021709828260804689920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (445170991429343362546822565447381987782434523302562745783744544836940914717251977531781125968211338826474894242632201947962087059635949069215937598062592000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1324794761423983441689056746908460980858208231823139082962987095805162583483643092159840425975442240152270583590468826239075165582993376432365164682055451058629 : Int) * 1000000000000000000000 + (-2079441541679835928251 : Int) * 4667956175090151457258970183865540152209540627065080337229357198469401565905572095923649259432431728213097387053623037897862934006448249312021709828260804689920) * (445170991429343362546822565447381987782434523302562745783744544836940914717251977531781125968211338826474894242632201947962087059635949069215937598062592000000000000000000000 : Int) = (-799364778881014941963608975205973006925042640435415531314193021036882478197130895371639267697114952626234222859509059999830320586785209133455042783671397517226994124985883467 : Int) * 4667956175090151457258970183865540152209540627065080337229357198469401565905572095923649259432431728213097387053623037897862934006448249312021709828260804689920 * 1000000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G021082E2LogY * q11EdgeS000G021082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G021082E2LogY * q11EdgeS000G021082E2LogP6) / ((1 : Rat) - (q11EdgeS000G021082E2LogY ^ 2))))) + ((q11EdgeS000G021082E2LogUp - q11EdgeS000G021082E2LogDown) / q11EdgeS000G021082E2LogDown)) + ((q11EdgeS000G021082E2LogK : Rat) * L2.lo)) = N3.frac (-799364778881014941963608975205973006925042640435415531314193021036882478197130895371639267697114952626234222859509059999830320586785209133455042783671397517226994124985883467) (445170991429343362546822565447381987782434523302562745783744544836940914717251977531781125968211338826474894242632201947962087059635949069215937598062592000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (445170991429343362546822565447381987782434523302562745783744544836940914717251977531781125968211338826474894242632201947962087059635949069215937598062592000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (-1974321971003 : Int) * 445170991429343362546822565447381987782434523302562745783744544836940914717251977531781125968211338826474894242632201947962087059635949069215937598062592000000000000000000000 ≤ (-799364778897076944849911979016590677071089175182558494152474986944914114574621543003064106607399775724614977975929170629359042143623978933777120833424768147333544830846477493 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 213402153250637230138999548516974114280301306919007325391426629158756161889784483172312820590629854425313715930232959817742312825718154882081657092918105027718955715822354432 rfl
  have hInt114 : (-799364778897076944849911979016590677071089175182558494152474986944914114574621543003064106607399775724614977975929170629359042143623978933777120833424768147333544830846477493 : Int) * 1099511627776 < ((-1974321971003 : Int)+1) * 445170991429343362546822565447381987782434523302562745783744544836940914717251977531781125968211338826474894242632201947962087059635949069215937598062592000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 231768838178706132407823016930407873502133216383555420392317915678184752827467494359468305377581484401161178312399242130219774233917794187134280505144486972281044284177645567 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G021082E2LogY * q11EdgeS000G021082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G021082E2LogY * q11EdgeS000G021082E2LogP6) / ((1 : Rat) - (q11EdgeS000G021082E2LogY ^ 2))))) + ((q11EdgeS000G021082E2LogK : Rat) * L2.hi))) = N3.frac (-1974321971003) 1099511627776 := root129_rdn_cert (-1974321971003 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (445170991429343362546822565447381987782434523302562745783744544836940914717251977531781125968211338826474894242632201947962087059635949069215937598062592000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((-1974321970962 : Int)-1) * 445170991429343362546822565447381987782434523302562745783744544836940914717251977531781125968211338826474894242632201947962087059635949069215937598062592000000000000000000000 < (-799364778881014941963608975205973006925042640435415531314193021036882478197130895371639267697114952626234222859509059999830320586785209133455042783671397517226994124985883467 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66921434938728702836662264889959673858224010519378876846847261200797556644068902346915654551004149253434170360069612603315518377758717668692210021498783949182476177383620607 rfl
  have hInt118 : (-799364778881014941963608975205973006925042640435415531314193021036882478197130895371639267697114952626234222859509059999830320586785209133455042783671397517226994124985883467 : Int) * 1099511627776 ≤ (-1974321970962 : Int) * 445170991429343362546822565447381987782434523302562745783744544836940914717251977531781125968211338826474894242632201947962087059635949069215937598062592000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 378249556490614659710160300557422313924210512783183868936897283636143358073183075184865471417207189573040723882562589344646568681877231400523727576563808050817523822616379392 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G021082E2LogY * q11EdgeS000G021082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G021082E2LogY * q11EdgeS000G021082E2LogP6) / ((1 : Rat) - (q11EdgeS000G021082E2LogY ^ 2))))) + ((q11EdgeS000G021082E2LogUp - q11EdgeS000G021082E2LogDown) / q11EdgeS000G021082E2LogDown)) + ((q11EdgeS000G021082E2LogK : Rat) * L2.lo))) = N3.frac (-1974321970962) 1099511627776 := root129_rup_cert (-1974321970962 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G021082E2LogPositive.lo = N3.frac (-1974321971003) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G021082E2LogPositive.hi = N3.frac (-987160985481) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (-1974321971003 : Int) * 1099511627776 = (-1974321971003 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G021082E2LogY * q11EdgeS000G021082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G021082E2LogY * q11EdgeS000G021082E2LogP6) / ((1 : Rat) - (q11EdgeS000G021082E2LogY ^ 2))))) + ((q11EdgeS000G021082E2LogK : Rat) * L2.hi))) = q11EdgeS000G021082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (-1974321970962 : Int) * 549755813888 = (-987160985481 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G021082E2LogY * q11EdgeS000G021082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G021082E2LogY * q11EdgeS000G021082E2LogP6) / ((1 : Rat) - (q11EdgeS000G021082E2LogY ^ 2))))) + ((q11EdgeS000G021082E2LogUp - q11EdgeS000G021082E2LogDown) / q11EdgeS000G021082E2LogDown)) + ((q11EdgeS000G021082E2LogK : Rat) * L2.lo))) = q11EdgeS000G021082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G021082E2LogValue : QI := ⟨((-1974321971003 : Rat) / 1099511627776), ((-987160985481 : Rat) / 549755813888)⟩
theorem q11EdgeS000G021082E2LogValue_exact : logI q11EdgeS000G021082E2LogArgument = q11EdgeS000G021082E2LogValue := by
  refine q11LogI082_exact q11EdgeS000G021082E2LogArgument q11EdgeS000G021082E2LogK q11EdgeS000G021082E2LogPositive q11EdgeS000G021082E2LogValue q11EdgeS000G021082E2LogK_exact q11EdgeS000G021082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082E2LogArgument = N3.frac (16221899840890699980281610881139594310481) (97709378136278240986551522360162025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97709378136278240986551522360162025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97709378136278240986551522360162024999999 rfl
  have hInt7 : (0 : Int) * 97709378136278240986551522360162025000000 < (16221899840890699980281610881139594310481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16221899840890699980281610881139594310480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G021082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G021082E2LogPositive.lo = N3.frac (-1974321971003) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G021082E2LogPositive.hi = N3.frac (-987160985481) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G021082E2LogValue.lo = N3.frac (-1974321971003) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G021082E2LogValue.hi = N3.frac (-987160985481) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1974321971003 : Int) * 1099511627776 = (-1974321971003 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G021082E2LogPositive.lo = q11EdgeS000G021082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-987160985481 : Int) * 549755813888 = (-987160985481 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G021082E2LogPositive.hi = q11EdgeS000G021082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G021082E2AtanMagnitude : Rat := ((126817247062686338441 : Rat) / 11801935787500000000)
def q11EdgeS000G021082E2AtanReduced : Rat := ((11801935787500000000 : Rat) / 126817247062686338441)
def q11EdgeS000G021082E2AtanRatio : Rat := ((11801935787500000000 : Rat) / 126817247062686338441)
def q11EdgeS000G021082E2AtanDown : Rat := ((51161675281 : Rat) / 549755813888)
def q11EdgeS000G021082E2AtanUp : Rat := ((102323350563 : Rat) / 1099511627776)
def q11EdgeS000G021082E2AtanIndex : Nat := 0
theorem q11EdgeS000G021082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G021082E2AtanArgument = q11EdgeS000G021082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS000G021082E2AtanArgument = N3.frac (126817247062686338441) (11801935787500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11801935787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11801935787499999999 rfl
  have hInt5 : (0 : Int) * 11801935787500000000 ≤ (126817247062686338441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 126817247062686338441 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G021082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G021082E2AtanMagnitude = N3.frac (126817247062686338441) (11801935787500000000) := rfl
  have hInt8 : (11801935787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11801935787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (126817247062686338441 : Int) * 11801935787500000000 = (126817247062686338441 : Int) * 11801935787500000000 := rfl
  have hBridge11 : q11EdgeS000G021082E2AtanArgument = q11EdgeS000G021082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G021082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS000G021082E2AtanMagnitude = q11EdgeS000G021082E2AtanReduced := by
  have hBridge1 : q11EdgeS000G021082E2AtanMagnitude = N3.frac (126817247062686338441) (11801935787500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11801935787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11801935787499999999 rfl
  have hInt5 : (1 : Int) * 11801935787500000000 < (126817247062686338441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 115015311275186338440 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G021082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (11801935787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (126817247062686338441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (126817247062686338441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 11801935787500000000 * (126817247062686338441 : Int) = (11801935787500000000 : Int) * 1 * (126817247062686338441 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G021082E2AtanMagnitude) = N3.frac (11801935787500000000) (126817247062686338441) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G021082E2AtanReduced = N3.frac (11801935787500000000) (126817247062686338441) := rfl
  have hInt14 : (126817247062686338441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (126817247062686338441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11801935787500000000 : Int) * 126817247062686338441 = (11801935787500000000 : Int) * 126817247062686338441 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G021082E2AtanMagnitude) = q11EdgeS000G021082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G021082E2AtanIndex_exact : atIdx q11EdgeS000G021082E2AtanReduced = q11EdgeS000G021082E2AtanIndex := by
  have hBridge1 : q11EdgeS000G021082E2AtanReduced = N3.frac (11801935787500000000) (126817247062686338441) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (126817247062686338441 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126817247062686338440 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (11801935787500000000 : Int) * 8 < (1 : Int) * 126817247062686338441 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32401760762686338440 rfl
  have hBridge13 : q11EdgeS000G021082E2AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G021082E2AtanIndex]
theorem q11EdgeS000G021082E2AtanRatio_exact : (q11EdgeS000G021082E2AtanReduced - (q11EdgeS000G021082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS000G021082E2AtanReduced * ((q11EdgeS000G021082E2AtanIndex : Rat) / 4)) = q11EdgeS000G021082E2AtanRatio := by
  have hBridge1 : q11EdgeS000G021082E2AtanReduced = N3.frac (11801935787500000000) (126817247062686338441) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G021082E2AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G021082E2AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G021082E2AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G021082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (126817247062686338441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (126817247062686338441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((11801935787500000000 : Int) * 1 - (0 : Int) * 126817247062686338441) * (126817247062686338441 : Int) = (11801935787500000000 : Int) * 126817247062686338441 * 1 := rfl
  have hBridge16 : (q11EdgeS000G021082E2AtanReduced - ((q11EdgeS000G021082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (11801935787500000000) (126817247062686338441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (126817247062686338441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11801935787500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 126817247062686338441 * 1 := rfl
  have hBridge22 : (q11EdgeS000G021082E2AtanReduced * ((q11EdgeS000G021082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G021082E2AtanReduced * ((q11EdgeS000G021082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (126817247062686338441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (126817247062686338441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (11801935787500000000 : Int) * 1 * (126817247062686338441 : Int) = (11801935787500000000 : Int) * 126817247062686338441 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G021082E2AtanReduced - ((q11EdgeS000G021082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G021082E2AtanReduced * ((q11EdgeS000G021082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (11801935787500000000) (126817247062686338441) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G021082E2AtanRatio = N3.frac (11801935787500000000) (126817247062686338441) := rfl
  have hInt35 : (126817247062686338441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (126817247062686338441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (11801935787500000000 : Int) * 126817247062686338441 = (11801935787500000000 : Int) * 126817247062686338441 := rfl
  have hBridge38 : ((q11EdgeS000G021082E2AtanReduced - ((q11EdgeS000G021082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G021082E2AtanReduced * ((q11EdgeS000G021082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G021082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G021082E2AtanDown_exact : rdn q11EdgeS000G021082E2AtanRatio = q11EdgeS000G021082E2AtanDown := by
  have hBridge1 : q11EdgeS000G021082E2AtanRatio = N3.frac (11801935787500000000) (126817247062686338441) := rfl
  have hInt2 : 0 < (126817247062686338441 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (102323350562 : Int) * 126817247062686338441 ≤ (11801935787500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 118934435853380446158 rfl
  have hInt4 : (11801935787500000000 : Int) * 1099511627776 < ((102323350562 : Int)+1) * 126817247062686338441 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7882811209305892282 rfl
  have hBridge5 : (rdn q11EdgeS000G021082E2AtanRatio) = N3.frac (102323350562) 1099511627776 := root129_rdn_cert (102323350562 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G021082E2AtanDown = N3.frac (51161675281) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (102323350562 : Int) * 549755813888 = (51161675281 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G021082E2AtanRatio) = q11EdgeS000G021082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G021082E2AtanUp_exact : rup q11EdgeS000G021082E2AtanRatio = q11EdgeS000G021082E2AtanUp := by
  have hBridge1 : q11EdgeS000G021082E2AtanRatio = N3.frac (11801935787500000000) (126817247062686338441) := rfl
  have hInt2 : 0 < (126817247062686338441 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((102323350563 : Int)-1) * 126817247062686338441 < (11801935787500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118934435853380446157 rfl
  have hInt4 : (11801935787500000000 : Int) * 1099511627776 ≤ (102323350563 : Int) * 126817247062686338441 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7882811209305892283 rfl
  have hBridge5 : (rup q11EdgeS000G021082E2AtanRatio) = N3.frac (102323350563) 1099511627776 := root129_rup_cert (102323350563 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G021082E2AtanUp = N3.frac (102323350563) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (102323350563 : Int) * 1099511627776 = (102323350563 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G021082E2AtanRatio) = q11EdgeS000G021082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G021082E2AtanH0 : Rat := ((8712694226901155844449479384041157573522329101043670652147645763059255469906890491925269079980474588891388196899420088037 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS000G021082E2AtanH1 : Rat := ((9587203079463128798427706056433380408152436859744811287711629725940718922608175748295479104774843 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS000G021082E2AtanH2 : Rat := ((19014080872944189631318843081786651309169688401745556586155492292711671717 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G021082E2AtanH3 : Rat := ((8982558628704418619098546179373573515259418309119 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G021082E2AtanH4 : Rat := ((3300988350782203852581335 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G021082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G021082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G021082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G021082E2AtanP1 : Rat := ((2617517017558486428961 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G021082E2AtanP2 : Rat := ((6851395337208273752449865350007610099539521 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G021082E2AtanP3 : Rat := ((17933643889163521135509463212112613139556800620194721833778467681 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G021082E2AtanP4 : Rat := ((46941618066719275201752377526599573293882495254333002562091404820609701417736240909441 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G021082E2AtanP5 : Rat := ((122870484121368600846226165044375641375898278804925196152719319290213018126147769157617345551602703080720801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G021082E2AtanP6 : Rat := ((321615583143332103946129990832905655050698196482781550725154776604853605119867068116917388571923613405411573637157170476361517761 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G021082E2AtanH6_exact : hsum (-q11EdgeS000G021082E2AtanDown ^ 2) 6 0 = q11EdgeS000G021082E2AtanH6 := by
  have hBridge1 : q11EdgeS000G021082E2AtanDown = N3.frac (51161675281) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51161675281 : Int) * (51161675281 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2617517017558486428961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G021082E2AtanDown * q11EdgeS000G021082E2AtanDown) = N3.frac (2617517017558486428961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082E2AtanDown ^ 2) = (q11EdgeS000G021082E2AtanDown * q11EdgeS000G021082E2AtanDown) := pow_two q11EdgeS000G021082E2AtanDown
  have hBridge8 : (q11EdgeS000G021082E2AtanDown ^ 2) = N3.frac (2617517017558486428961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082E2AtanDown ^ 2)) = N3.frac (-2617517017558486428961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2617517017558486428961) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G021082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G021082E2AtanH5_exact : hsum (-q11EdgeS000G021082E2AtanDown ^ 2) 5 1 = q11EdgeS000G021082E2AtanH5 := by
  have hBridge1 : q11EdgeS000G021082E2AtanDown = N3.frac (51161675281) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51161675281 : Int) * (51161675281 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2617517017558486428961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G021082E2AtanDown * q11EdgeS000G021082E2AtanDown) = N3.frac (2617517017558486428961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082E2AtanDown ^ 2) = (q11EdgeS000G021082E2AtanDown * q11EdgeS000G021082E2AtanDown) := pow_two q11EdgeS000G021082E2AtanDown
  have hBridge8 : (q11EdgeS000G021082E2AtanDown ^ 2) = N3.frac (2617517017558486428961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082E2AtanDown ^ 2)) = N3.frac (-2617517017558486428961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2617517017558486428961) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2617517017558486428961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G021082E2AtanDown ^ 2)) * q11EdgeS000G021082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G021082E2AtanDown ^ 2)) * q11EdgeS000G021082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G021082E2AtanDown ^ 2)) * q11EdgeS000G021082E2AtanH6)) = q11EdgeS000G021082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082E2AtanDown ^ 2) 5 0 q11EdgeS000G021082E2AtanH6 q11EdgeS000G021082E2AtanH5 q11EdgeS000G021082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_60e455b54cbcc0e8 : q11EdgeS000G021082E2AtanH4 = N3.frac (3300988350782203852581335) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G021082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082E2AtanH4_exact : hsum (-q11EdgeS000G021082E2AtanDown ^ 2) 4 2 = q11EdgeS000G021082E2AtanH4 := by
  have hBridge1 : q11EdgeS000G021082E2AtanDown = N3.frac (51161675281) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51161675281 : Int) * (51161675281 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2617517017558486428961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G021082E2AtanDown * q11EdgeS000G021082E2AtanDown) = N3.frac (2617517017558486428961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082E2AtanDown ^ 2) = (q11EdgeS000G021082E2AtanDown * q11EdgeS000G021082E2AtanDown) := pow_two q11EdgeS000G021082E2AtanDown
  have hBridge8 : (q11EdgeS000G021082E2AtanDown ^ 2) = N3.frac (2617517017558486428961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082E2AtanDown ^ 2)) = N3.frac (-2617517017558486428961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2617517017558486428961) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082E2AtanH4 = N3.frac (3300988350782203852581335) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_60e455b54cbcc0e8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2617517017558486428961 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2617517017558486428961 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G021082E2AtanDown ^ 2)) * q11EdgeS000G021082E2AtanH5) = N3.frac (-2617517017558486428961) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2617517017558486428961 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3300988350782203852581335 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G021082E2AtanDown ^ 2)) * q11EdgeS000G021082E2AtanH5)) = N3.frac (3300988350782203852581335) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3300988350782203852581335 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3300988350782203852581335 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G021082E2AtanDown ^ 2)) * q11EdgeS000G021082E2AtanH5)) = q11EdgeS000G021082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082E2AtanDown ^ 2) 4 1 q11EdgeS000G021082E2AtanH5 q11EdgeS000G021082E2AtanH4 q11EdgeS000G021082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_323ac15e314554a9 : q11EdgeS000G021082E2AtanH3 = N3.frac (8982558628704418619098546179373573515259418309119) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G021082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082E2AtanH3_exact : hsum (-q11EdgeS000G021082E2AtanDown ^ 2) 3 3 = q11EdgeS000G021082E2AtanH3 := by
  have hBridge1 : q11EdgeS000G021082E2AtanDown = N3.frac (51161675281) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51161675281 : Int) * (51161675281 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2617517017558486428961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G021082E2AtanDown * q11EdgeS000G021082E2AtanDown) = N3.frac (2617517017558486428961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082E2AtanDown ^ 2) = (q11EdgeS000G021082E2AtanDown * q11EdgeS000G021082E2AtanDown) := pow_two q11EdgeS000G021082E2AtanDown
  have hBridge8 : (q11EdgeS000G021082E2AtanDown ^ 2) = N3.frac (2617517017558486428961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082E2AtanDown ^ 2)) = N3.frac (-2617517017558486428961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2617517017558486428961) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082E2AtanH3 = N3.frac (8982558628704418619098546179373573515259418309119) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_323ac15e314554a9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082E2AtanH4 = N3.frac (3300988350782203852581335) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_60e455b54cbcc0e8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2617517017558486428961 : Int) * (3300988350782203852581335 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-8640393182934741040964817579775381265952042935 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G021082E2AtanDown ^ 2)) * q11EdgeS000G021082E2AtanH4) = N3.frac (-8640393182934741040964817579775381265952042935) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-8640393182934741040964817579775381265952042935 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8982558628704418619098546179373573515259418309119 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G021082E2AtanDown ^ 2)) * q11EdgeS000G021082E2AtanH4)) = N3.frac (8982558628704418619098546179373573515259418309119) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8982558628704418619098546179373573515259418309119 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8982558628704418619098546179373573515259418309119 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G021082E2AtanDown ^ 2)) * q11EdgeS000G021082E2AtanH4)) = q11EdgeS000G021082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082E2AtanDown ^ 2) 3 2 q11EdgeS000G021082E2AtanH4 q11EdgeS000G021082E2AtanH3 q11EdgeS000G021082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_da1f014b4ebf2497 : q11EdgeS000G021082E2AtanH2 = N3.frac (19014080872944189631318843081786651309169688401745556586155492292711671717) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G021082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082E2AtanH2_exact : hsum (-q11EdgeS000G021082E2AtanDown ^ 2) 2 4 = q11EdgeS000G021082E2AtanH2 := by
  have hBridge1 : q11EdgeS000G021082E2AtanDown = N3.frac (51161675281) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51161675281 : Int) * (51161675281 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2617517017558486428961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G021082E2AtanDown * q11EdgeS000G021082E2AtanDown) = N3.frac (2617517017558486428961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082E2AtanDown ^ 2) = (q11EdgeS000G021082E2AtanDown * q11EdgeS000G021082E2AtanDown) := pow_two q11EdgeS000G021082E2AtanDown
  have hBridge8 : (q11EdgeS000G021082E2AtanDown ^ 2) = N3.frac (2617517017558486428961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082E2AtanDown ^ 2)) = N3.frac (-2617517017558486428961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2617517017558486428961) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082E2AtanH2 = N3.frac (19014080872944189631318843081786651309169688401745556586155492292711671717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_da1f014b4ebf2497
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082E2AtanH3 = N3.frac (8982558628704418619098546179373573515259418309119) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_323ac15e314554a9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2617517017558486428961 : Int) * (8982558628704418619098546179373573515259418309119 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-23512000071850637490060033689052649004957133822150988951004971131995359 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G021082E2AtanDown ^ 2)) * q11EdgeS000G021082E2AtanH3) = N3.frac (-23512000071850637490060033689052649004957133822150988951004971131995359) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-23512000071850637490060033689052649004957133822150988951004971131995359 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19014080872944189631318843081786651309169688401745556586155492292711671717 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G021082E2AtanDown ^ 2)) * q11EdgeS000G021082E2AtanH3)) = N3.frac (19014080872944189631318843081786651309169688401745556586155492292711671717) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19014080872944189631318843081786651309169688401745556586155492292711671717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19014080872944189631318843081786651309169688401745556586155492292711671717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G021082E2AtanDown ^ 2)) * q11EdgeS000G021082E2AtanH3)) = q11EdgeS000G021082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082E2AtanDown ^ 2) 2 3 q11EdgeS000G021082E2AtanH3 q11EdgeS000G021082E2AtanH2 q11EdgeS000G021082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_69fbf0857aa4896f : q11EdgeS000G021082E2AtanH1 = N3.frac (9587203079463128798427706056433380408152436859744811287711629725940718922608175748295479104774843) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G021082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082E2AtanH1_exact : hsum (-q11EdgeS000G021082E2AtanDown ^ 2) 1 5 = q11EdgeS000G021082E2AtanH1 := by
  have hBridge1 : q11EdgeS000G021082E2AtanDown = N3.frac (51161675281) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51161675281 : Int) * (51161675281 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2617517017558486428961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G021082E2AtanDown * q11EdgeS000G021082E2AtanDown) = N3.frac (2617517017558486428961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082E2AtanDown ^ 2) = (q11EdgeS000G021082E2AtanDown * q11EdgeS000G021082E2AtanDown) := pow_two q11EdgeS000G021082E2AtanDown
  have hBridge8 : (q11EdgeS000G021082E2AtanDown ^ 2) = N3.frac (2617517017558486428961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082E2AtanDown ^ 2)) = N3.frac (-2617517017558486428961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2617517017558486428961) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082E2AtanH1 = N3.frac (9587203079463128798427706056433380408152436859744811287711629725940718922608175748295479104774843) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_69fbf0857aa4896f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082E2AtanH2 = N3.frac (19014080872944189631318843081786651309169688401745556586155492292711671717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_da1f014b4ebf2497
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2617517017558486428961 : Int) * (19014080872944189631318843081786651309169688401745556586155492292711671717 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-49769680258164737377958281948778546402733934481493201697874403100936480816198608253431873396037 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G021082E2AtanDown ^ 2)) * q11EdgeS000G021082E2AtanH2) = N3.frac (-49769680258164737377958281948778546402733934481493201697874403100936480816198608253431873396037) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-49769680258164737377958281948778546402733934481493201697874403100936480816198608253431873396037 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9587203079463128798427706056433380408152436859744811287711629725940718922608175748295479104774843 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G021082E2AtanDown ^ 2)) * q11EdgeS000G021082E2AtanH2)) = N3.frac (9587203079463128798427706056433380408152436859744811287711629725940718922608175748295479104774843) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9587203079463128798427706056433380408152436859744811287711629725940718922608175748295479104774843 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9587203079463128798427706056433380408152436859744811287711629725940718922608175748295479104774843 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G021082E2AtanDown ^ 2)) * q11EdgeS000G021082E2AtanH2)) = q11EdgeS000G021082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082E2AtanDown ^ 2) 1 4 q11EdgeS000G021082E2AtanH2 q11EdgeS000G021082E2AtanH1 q11EdgeS000G021082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_34becbb5002051c5 : q11EdgeS000G021082E2AtanH0 = N3.frac (8712694226901155844449479384041157573522329101043670652147645763059255469906890491925269079980474588891388196899420088037) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G021082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082E2AtanH0_exact : hsum (-q11EdgeS000G021082E2AtanDown ^ 2) 0 6 = q11EdgeS000G021082E2AtanH0 := by
  have hBridge1 : q11EdgeS000G021082E2AtanDown = N3.frac (51161675281) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51161675281 : Int) * (51161675281 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2617517017558486428961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G021082E2AtanDown * q11EdgeS000G021082E2AtanDown) = N3.frac (2617517017558486428961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082E2AtanDown ^ 2) = (q11EdgeS000G021082E2AtanDown * q11EdgeS000G021082E2AtanDown) := pow_two q11EdgeS000G021082E2AtanDown
  have hBridge8 : (q11EdgeS000G021082E2AtanDown ^ 2) = N3.frac (2617517017558486428961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082E2AtanDown ^ 2)) = N3.frac (-2617517017558486428961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2617517017558486428961) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082E2AtanH0 = N3.frac (8712694226901155844449479384041157573522329101043670652147645763059255469906890491925269079980474588891388196899420088037) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_34becbb5002051c5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082E2AtanH1 = N3.frac (9587203079463128798427706056433380408152436859744811287711629725940718922608175748295479104774843) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_69fbf0857aa4896f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2617517017558486428961 : Int) * (9587203079463128798427706056433380408152436859744811287711629725940718922608175748295479104774843 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-25094667211283865665520548566690223892153879574746800936567782266275790140330933261958604702804303613889626231019428123 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G021082E2AtanDown ^ 2)) * q11EdgeS000G021082E2AtanH1) = N3.frac (-25094667211283865665520548566690223892153879574746800936567782266275790140330933261958604702804303613889626231019428123) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-25094667211283865665520548566690223892153879574746800936567782266275790140330933261958604702804303613889626231019428123 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8712694226901155844449479384041157573522329101043670652147645763059255469906890491925269079980474588891388196899420088037 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G021082E2AtanDown ^ 2)) * q11EdgeS000G021082E2AtanH1)) = N3.frac (8712694226901155844449479384041157573522329101043670652147645763059255469906890491925269079980474588891388196899420088037) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8712694226901155844449479384041157573522329101043670652147645763059255469906890491925269079980474588891388196899420088037 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8712694226901155844449479384041157573522329101043670652147645763059255469906890491925269079980474588891388196899420088037 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G021082E2AtanDown ^ 2)) * q11EdgeS000G021082E2AtanH1)) = q11EdgeS000G021082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082E2AtanDown ^ 2) 0 5 q11EdgeS000G021082E2AtanH1 q11EdgeS000G021082E2AtanH0 q11EdgeS000G021082E2AtanH1_exact hBridge33
theorem q11EdgeS000G021082E2AtanP0_exact : (q11EdgeS000G021082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G021082E2AtanP0 := by
  have hBridge1 : q11EdgeS000G021082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G021082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_115e473716adfba2 : q11EdgeS000G021082E2AtanP1 = N3.frac (2617517017558486428961) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G021082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082E2AtanP1_exact : (q11EdgeS000G021082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G021082E2AtanP1 := by
  have hBridge1 : q11EdgeS000G021082E2AtanP1 = N3.frac (2617517017558486428961) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_115e473716adfba2
  have hBridge2 : q11EdgeS000G021082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G021082E2AtanDown = N3.frac (51161675281) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51161675281 : Int) * (51161675281 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2617517017558486428961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G021082E2AtanDown * q11EdgeS000G021082E2AtanDown) = N3.frac (2617517017558486428961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082E2AtanDown ^ 2) = (q11EdgeS000G021082E2AtanDown * q11EdgeS000G021082E2AtanDown) := pow_two q11EdgeS000G021082E2AtanDown
  have hBridge10 : (q11EdgeS000G021082E2AtanDown ^ 2) = N3.frac (2617517017558486428961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2617517017558486428961 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2617517017558486428961 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082E2AtanP0 * (q11EdgeS000G021082E2AtanDown ^ 2)) = N3.frac (2617517017558486428961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2617517017558486428961 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2617517017558486428961 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082E2AtanP0 * (q11EdgeS000G021082E2AtanDown ^ 2)) = q11EdgeS000G021082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082E2AtanDown ^ 2) 0 q11EdgeS000G021082E2AtanP0 q11EdgeS000G021082E2AtanP1 q11EdgeS000G021082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9e5b36020080d6a7 : q11EdgeS000G021082E2AtanP2 = N3.frac (6851395337208273752449865350007610099539521) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G021082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082E2AtanP2_exact : (q11EdgeS000G021082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G021082E2AtanP2 := by
  have hBridge1 : q11EdgeS000G021082E2AtanP2 = N3.frac (6851395337208273752449865350007610099539521) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9e5b36020080d6a7
  have hBridge2 : q11EdgeS000G021082E2AtanP1 = N3.frac (2617517017558486428961) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_115e473716adfba2
  have hBridge3 : q11EdgeS000G021082E2AtanDown = N3.frac (51161675281) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51161675281 : Int) * (51161675281 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2617517017558486428961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G021082E2AtanDown * q11EdgeS000G021082E2AtanDown) = N3.frac (2617517017558486428961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082E2AtanDown ^ 2) = (q11EdgeS000G021082E2AtanDown * q11EdgeS000G021082E2AtanDown) := pow_two q11EdgeS000G021082E2AtanDown
  have hBridge10 : (q11EdgeS000G021082E2AtanDown ^ 2) = N3.frac (2617517017558486428961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2617517017558486428961 : Int) * (2617517017558486428961 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (6851395337208273752449865350007610099539521 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082E2AtanP1 * (q11EdgeS000G021082E2AtanDown ^ 2)) = N3.frac (6851395337208273752449865350007610099539521) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6851395337208273752449865350007610099539521 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (6851395337208273752449865350007610099539521 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082E2AtanP1 * (q11EdgeS000G021082E2AtanDown ^ 2)) = q11EdgeS000G021082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082E2AtanDown ^ 2) 1 q11EdgeS000G021082E2AtanP1 q11EdgeS000G021082E2AtanP2 q11EdgeS000G021082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7211cf4ceb808279 : q11EdgeS000G021082E2AtanP3 = N3.frac (17933643889163521135509463212112613139556800620194721833778467681) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G021082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082E2AtanP3_exact : (q11EdgeS000G021082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G021082E2AtanP3 := by
  have hBridge1 : q11EdgeS000G021082E2AtanP3 = N3.frac (17933643889163521135509463212112613139556800620194721833778467681) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7211cf4ceb808279
  have hBridge2 : q11EdgeS000G021082E2AtanP2 = N3.frac (6851395337208273752449865350007610099539521) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9e5b36020080d6a7
  have hBridge3 : q11EdgeS000G021082E2AtanDown = N3.frac (51161675281) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51161675281 : Int) * (51161675281 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2617517017558486428961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G021082E2AtanDown * q11EdgeS000G021082E2AtanDown) = N3.frac (2617517017558486428961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082E2AtanDown ^ 2) = (q11EdgeS000G021082E2AtanDown * q11EdgeS000G021082E2AtanDown) := pow_two q11EdgeS000G021082E2AtanDown
  have hBridge10 : (q11EdgeS000G021082E2AtanDown ^ 2) = N3.frac (2617517017558486428961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6851395337208273752449865350007610099539521 : Int) * (2617517017558486428961 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (17933643889163521135509463212112613139556800620194721833778467681 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082E2AtanP2 * (q11EdgeS000G021082E2AtanDown ^ 2)) = N3.frac (17933643889163521135509463212112613139556800620194721833778467681) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17933643889163521135509463212112613139556800620194721833778467681 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (17933643889163521135509463212112613139556800620194721833778467681 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082E2AtanP2 * (q11EdgeS000G021082E2AtanDown ^ 2)) = q11EdgeS000G021082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082E2AtanDown ^ 2) 2 q11EdgeS000G021082E2AtanP2 q11EdgeS000G021082E2AtanP3 q11EdgeS000G021082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3af708eeebeac33e : q11EdgeS000G021082E2AtanP4 = N3.frac (46941618066719275201752377526599573293882495254333002562091404820609701417736240909441) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G021082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082E2AtanP4_exact : (q11EdgeS000G021082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G021082E2AtanP4 := by
  have hBridge1 : q11EdgeS000G021082E2AtanP4 = N3.frac (46941618066719275201752377526599573293882495254333002562091404820609701417736240909441) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3af708eeebeac33e
  have hBridge2 : q11EdgeS000G021082E2AtanP3 = N3.frac (17933643889163521135509463212112613139556800620194721833778467681) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7211cf4ceb808279
  have hBridge3 : q11EdgeS000G021082E2AtanDown = N3.frac (51161675281) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51161675281 : Int) * (51161675281 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2617517017558486428961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G021082E2AtanDown * q11EdgeS000G021082E2AtanDown) = N3.frac (2617517017558486428961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082E2AtanDown ^ 2) = (q11EdgeS000G021082E2AtanDown * q11EdgeS000G021082E2AtanDown) := pow_two q11EdgeS000G021082E2AtanDown
  have hBridge10 : (q11EdgeS000G021082E2AtanDown ^ 2) = N3.frac (2617517017558486428961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17933643889163521135509463212112613139556800620194721833778467681 : Int) * (2617517017558486428961 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (46941618066719275201752377526599573293882495254333002562091404820609701417736240909441 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082E2AtanP3 * (q11EdgeS000G021082E2AtanDown ^ 2)) = N3.frac (46941618066719275201752377526599573293882495254333002562091404820609701417736240909441) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46941618066719275201752377526599573293882495254333002562091404820609701417736240909441 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (46941618066719275201752377526599573293882495254333002562091404820609701417736240909441 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082E2AtanP3 * (q11EdgeS000G021082E2AtanDown ^ 2)) = q11EdgeS000G021082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082E2AtanDown ^ 2) 3 q11EdgeS000G021082E2AtanP3 q11EdgeS000G021082E2AtanP4 q11EdgeS000G021082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d5613babf25db053 : q11EdgeS000G021082E2AtanP5 = N3.frac (122870484121368600846226165044375641375898278804925196152719319290213018126147769157617345551602703080720801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G021082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082E2AtanP5_exact : (q11EdgeS000G021082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G021082E2AtanP5 := by
  have hBridge1 : q11EdgeS000G021082E2AtanP5 = N3.frac (122870484121368600846226165044375641375898278804925196152719319290213018126147769157617345551602703080720801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d5613babf25db053
  have hBridge2 : q11EdgeS000G021082E2AtanP4 = N3.frac (46941618066719275201752377526599573293882495254333002562091404820609701417736240909441) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3af708eeebeac33e
  have hBridge3 : q11EdgeS000G021082E2AtanDown = N3.frac (51161675281) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51161675281 : Int) * (51161675281 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2617517017558486428961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G021082E2AtanDown * q11EdgeS000G021082E2AtanDown) = N3.frac (2617517017558486428961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082E2AtanDown ^ 2) = (q11EdgeS000G021082E2AtanDown * q11EdgeS000G021082E2AtanDown) := pow_two q11EdgeS000G021082E2AtanDown
  have hBridge10 : (q11EdgeS000G021082E2AtanDown ^ 2) = N3.frac (2617517017558486428961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (46941618066719275201752377526599573293882495254333002562091404820609701417736240909441 : Int) * (2617517017558486428961 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (122870484121368600846226165044375641375898278804925196152719319290213018126147769157617345551602703080720801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082E2AtanP4 * (q11EdgeS000G021082E2AtanDown ^ 2)) = N3.frac (122870484121368600846226165044375641375898278804925196152719319290213018126147769157617345551602703080720801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (122870484121368600846226165044375641375898278804925196152719319290213018126147769157617345551602703080720801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (122870484121368600846226165044375641375898278804925196152719319290213018126147769157617345551602703080720801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082E2AtanP4 * (q11EdgeS000G021082E2AtanDown ^ 2)) = q11EdgeS000G021082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082E2AtanDown ^ 2) 4 q11EdgeS000G021082E2AtanP4 q11EdgeS000G021082E2AtanP5 q11EdgeS000G021082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_71aae834cad3a849 : q11EdgeS000G021082E2AtanP6 = N3.frac (321615583143332103946129990832905655050698196482781550725154776604853605119867068116917388571923613405411573637157170476361517761) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G021082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082E2AtanP6_exact : (q11EdgeS000G021082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G021082E2AtanP6 := by
  have hBridge1 : q11EdgeS000G021082E2AtanP6 = N3.frac (321615583143332103946129990832905655050698196482781550725154776604853605119867068116917388571923613405411573637157170476361517761) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_71aae834cad3a849
  have hBridge2 : q11EdgeS000G021082E2AtanP5 = N3.frac (122870484121368600846226165044375641375898278804925196152719319290213018126147769157617345551602703080720801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d5613babf25db053
  have hBridge3 : q11EdgeS000G021082E2AtanDown = N3.frac (51161675281) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51161675281 : Int) * (51161675281 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2617517017558486428961 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G021082E2AtanDown * q11EdgeS000G021082E2AtanDown) = N3.frac (2617517017558486428961) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082E2AtanDown ^ 2) = (q11EdgeS000G021082E2AtanDown * q11EdgeS000G021082E2AtanDown) := pow_two q11EdgeS000G021082E2AtanDown
  have hBridge10 : (q11EdgeS000G021082E2AtanDown ^ 2) = N3.frac (2617517017558486428961) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (122870484121368600846226165044375641375898278804925196152719319290213018126147769157617345551602703080720801 : Int) * (2617517017558486428961 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (321615583143332103946129990832905655050698196482781550725154776604853605119867068116917388571923613405411573637157170476361517761 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082E2AtanP5 * (q11EdgeS000G021082E2AtanDown ^ 2)) = N3.frac (321615583143332103946129990832905655050698196482781550725154776604853605119867068116917388571923613405411573637157170476361517761) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (321615583143332103946129990832905655050698196482781550725154776604853605119867068116917388571923613405411573637157170476361517761 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (321615583143332103946129990832905655050698196482781550725154776604853605119867068116917388571923613405411573637157170476361517761 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082E2AtanP5 * (q11EdgeS000G021082E2AtanDown ^ 2)) = q11EdgeS000G021082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082E2AtanDown ^ 2) 5 q11EdgeS000G021082E2AtanP5 q11EdgeS000G021082E2AtanP6 q11EdgeS000G021082E2AtanP5_exact hBridge19
def q11EdgeS000G021082E2AtanSeries : QI := ⟨((1751379426461112974979798781442768377155970867268472744349215107624347999891627431589060858142148712757560726406138206890845529164403329781428691539508340519 : Rat) / (45045 * 2 ^ 507)), ((1751379426478392429142273334366437677035408519879919802974468652528970881619698674600897854611420443884367726898744893129925441968461508571425676305793800409 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G021082E2AtanShifted : QI := ⟨((1751379426461112974979798781442768377155970867268472744349215107624347999891627431589060858142148712757560726406138206890845529164403329781428691539508340519 : Rat) / (45045 * 2 ^ 507)), ((1751379426478392429142273334366437677035408519879919802974468652528970881619698674600897854611420443884367726898744893129925441968461508571425676305793800409 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G021082E2AtanPositive : QI := ⟨((532058295935650704216444521127725073773083982123431133100927214157332974924787892164957385224236209221240589339800015787413939548873816939347594296013514100926603264944971 : Rat) / (859165191650390625 * 2 ^ 507)), ((532058295935980283650969867427479895447844302705694136432391536726638188622815067175722590959615672663749779276061225504301440213459593889518254452488495040968255895868597 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G021082E2AtanValue : QI := ⟨((406269836301 : Rat) / 274877906944), ((812539672603 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_80578da06868f4f5 : q11EdgeS000G021082E2AtanSeries.lo = N3.frac (1751379426461112974979798781442768377155970867268472744349215107624347999891627431589060858142148712757560726406138206890845529164403329781428691539508340519) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G021082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a66dac56739c2442 : q11EdgeS000G021082E2AtanSeries.hi = N3.frac (1751379426478392429142273334366437677035408519879919802974468652528970881619698674600897854611420443884367726898744893129925441968461508571425676305793800409) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G021082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082E2AtanSeries_exact : atser q11EdgeS000G021082E2AtanRatio = q11EdgeS000G021082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G021082E2AtanRatio q11EdgeS000G021082E2AtanDown q11EdgeS000G021082E2AtanUp q11EdgeS000G021082E2AtanH0 q11EdgeS000G021082E2AtanP6 q11EdgeS000G021082E2AtanSeries
    q11EdgeS000G021082E2AtanDown_exact q11EdgeS000G021082E2AtanUp_exact q11EdgeS000G021082E2AtanH0_exact q11EdgeS000G021082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082E2AtanDown = N3.frac (51161675281) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G021082E2AtanUp = N3.frac (102323350563) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G021082E2AtanH0 = N3.frac (8712694226901155844449479384041157573522329101043670652147645763059255469906890491925269079980474588891388196899420088037) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_34becbb5002051c5
  have hBridge7 : q11EdgeS000G021082E2AtanP6 = N3.frac (321615583143332103946129990832905655050698196482781550725154776604853605119867068116917388571923613405411573637157170476361517761) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_71aae834cad3a849
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (51161675281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51161675281 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G021082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (51161675281 : Int) * (8712694226901155844449479384041157573522329101043670652147645763059255469906890491925269079980474588891388196899420088037 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (445756032859360270197299610455817597315903284870412916105487357798253093512999398652306969188510658737133172707084221561357426713397 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G021082E2AtanDown * q11EdgeS000G021082E2AtanH0) = N3.frac (445756032859360270197299610455817597315903284870412916105487357798253093512999398652306969188510658737133172707084221561357426713397) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (51161675281 : Int) * (321615583143332103946129990832905655050698196482781550725154776604853605119867068116917388571923613405411573637157170476361517761 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (16454392030088614382434441307608625853412418720784406005857998759123615793684838020883235576819256222583845538583455271872368058052596165841 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G021082E2AtanDown * q11EdgeS000G021082E2AtanP6) = N3.frac (16454392030088614382434441307608625853412418720784406005857998759123615793684838020883235576819256222583845538583455271872368058052596165841) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (16454392030088614382434441307608625853412418720784406005857998759123615793684838020883235576819256222583845538583455271872368058052596165841 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (16454392030088614382434441307608625853412418720784406005857998759123615793684838020883235576819256222583845538583455271872368058052596165841 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G021082E2AtanDown * q11EdgeS000G021082E2AtanP6) / (13 : Rat)) = N3.frac (16454392030088614382434441307608625853412418720784406005857998759123615793684838020883235576819256222583845538583455271872368058052596165841) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((445756032859360270197299610455817597315903284870412916105487357798253093512999398652306969188510658737133172707084221561357426713397 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (16454392030088614382434441307608625853412418720784406005857998759123615793684838020883235576819256222583845538583455271872368058052596165841 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1751379426461112974979798781442768377155970867268472744349215107624347999891627431589060858142148712757560726406138206890845529164403329781428691539508340519 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G021082E2AtanDown * q11EdgeS000G021082E2AtanH0) - ((q11EdgeS000G021082E2AtanDown * q11EdgeS000G021082E2AtanP6) / (13 : Rat))) = N3.frac (1751379426461112974979798781442768377155970867268472744349215107624347999891627431589060858142148712757560726406138206890845529164403329781428691539508340519) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((445756032859360270197299610455817597315903284870412916105487357798253093512999398652306969188510658737133172707084221561357426713397 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (16454392030088614382434441307608625853412418720784406005857998759123615793684838020883235576819256222583845538583455271872368058052596165841 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1751379426461227003916567295540438647834232595045636892410950143557968595823028158246511094069633433580108083851760712940427912509437405292070996030937618649 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G021082E2AtanDown * q11EdgeS000G021082E2AtanH0) + ((q11EdgeS000G021082E2AtanDown * q11EdgeS000G021082E2AtanP6) / (13 : Rat))) = N3.frac (1751379426461227003916567295540438647834232595045636892410950143557968595823028158246511094069633433580108083851760712940427912509437405292070996030937618649) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((102323350563 : Int) * 549755813888 - (51161675281 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G021082E2AtanUp - q11EdgeS000G021082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1751379426461227003916567295540438647834232595045636892410950143557968595823028158246511094069633433580108083851760712940427912509437405292070996030937618649 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1751379426478392429142273334366437677035408519879919802974468652528970881619698674600897854611420443884367726898744893129925441968461508571425676305793800409 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G021082E2AtanDown * q11EdgeS000G021082E2AtanH0) + ((q11EdgeS000G021082E2AtanDown * q11EdgeS000G021082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G021082E2AtanUp - q11EdgeS000G021082E2AtanDown)) = N3.frac (1751379426478392429142273334366437677035408519879919802974468652528970881619698674600897854611420443884367726898744893129925441968461508571425676305793800409) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G021082E2AtanSeries.lo = N3.frac (1751379426461112974979798781442768377155970867268472744349215107624347999891627431589060858142148712757560726406138206890845529164403329781428691539508340519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_80578da06868f4f5
  have hBridge52 : q11EdgeS000G021082E2AtanSeries.hi = N3.frac (1751379426478392429142273334366437677035408519879919802974468652528970881619698674600897854611420443884367726898744893129925441968461508571425676305793800409) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a66dac56739c2442
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1751379426461112974979798781442768377155970867268472744349215107624347999891627431589060858142148712757560726406138206890845529164403329781428691539508340519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1751379426461112974979798781442768377155970867268472744349215107624347999891627431589060858142148712757560726406138206890845529164403329781428691539508340519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G021082E2AtanDown * q11EdgeS000G021082E2AtanH0) - ((q11EdgeS000G021082E2AtanDown * q11EdgeS000G021082E2AtanP6) / (13 : Rat))) = q11EdgeS000G021082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1751379426478392429142273334366437677035408519879919802974468652528970881619698674600897854611420443884367726898744893129925441968461508571425676305793800409 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1751379426478392429142273334366437677035408519879919802974468652528970881619698674600897854611420443884367726898744893129925441968461508571425676305793800409 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G021082E2AtanDown * q11EdgeS000G021082E2AtanH0) + ((q11EdgeS000G021082E2AtanDown * q11EdgeS000G021082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G021082E2AtanUp - q11EdgeS000G021082E2AtanDown)) = q11EdgeS000G021082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c9b9b5a3ecd3ebca : q11EdgeS000G021082E2AtanShifted.lo = N3.frac (1751379426461112974979798781442768377155970867268472744349215107624347999891627431589060858142148712757560726406138206890845529164403329781428691539508340519) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G021082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_435360191486f4f1 : q11EdgeS000G021082E2AtanShifted.hi = N3.frac (1751379426478392429142273334366437677035408519879919802974468652528970881619698674600897854611420443884367726898744893129925441968461508571425676305793800409) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G021082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082E2AtanShifted_exact : atanS q11EdgeS000G021082E2AtanReduced = q11EdgeS000G021082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G021082E2AtanReduced q11EdgeS000G021082E2AtanRatio q11EdgeS000G021082E2AtanIndex q11EdgeS000G021082E2AtanSeries q11EdgeS000G021082E2AtanShifted
    q11EdgeS000G021082E2AtanIndex_exact q11EdgeS000G021082E2AtanRatio_exact q11EdgeS000G021082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082E2AtanSeries.lo = N3.frac (1751379426461112974979798781442768377155970867268472744349215107624347999891627431589060858142148712757560726406138206890845529164403329781428691539508340519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_80578da06868f4f5
  have hBridge5 : q11EdgeS000G021082E2AtanSeries.hi = N3.frac (1751379426478392429142273334366437677035408519879919802974468652528970881619698674600897854611420443884367726898744893129925441968461508571425676305793800409) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a66dac56739c2442
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1751379426461112974979798781442768377155970867268472744349215107624347999891627431589060858142148712757560726406138206890845529164403329781428691539508340519 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1751379426461112974979798781442768377155970867268472744349215107624347999891627431589060858142148712757560726406138206890845529164403329781428691539508340519 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G021082E2AtanSeries.lo) = N3.frac (1751379426461112974979798781442768377155970867268472744349215107624347999891627431589060858142148712757560726406138206890845529164403329781428691539508340519) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1751379426478392429142273334366437677035408519879919802974468652528970881619698674600897854611420443884367726898744893129925441968461508571425676305793800409 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1751379426478392429142273334366437677035408519879919802974468652528970881619698674600897854611420443884367726898744893129925441968461508571425676305793800409 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G021082E2AtanSeries.hi) = N3.frac (1751379426478392429142273334366437677035408519879919802974468652528970881619698674600897854611420443884367726898744893129925441968461508571425676305793800409) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G021082E2AtanShifted.lo = N3.frac (1751379426461112974979798781442768377155970867268472744349215107624347999891627431589060858142148712757560726406138206890845529164403329781428691539508340519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c9b9b5a3ecd3ebca
  have hBridge17 : q11EdgeS000G021082E2AtanShifted.hi = N3.frac (1751379426478392429142273334366437677035408519879919802974468652528970881619698674600897854611420443884367726898744893129925441968461508571425676305793800409) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_435360191486f4f1
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1751379426461112974979798781442768377155970867268472744349215107624347999891627431589060858142148712757560726406138206890845529164403329781428691539508340519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1751379426461112974979798781442768377155970867268472744349215107624347999891627431589060858142148712757560726406138206890845529164403329781428691539508340519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G021082E2AtanSeries.lo) = q11EdgeS000G021082E2AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1751379426478392429142273334366437677035408519879919802974468652528970881619698674600897854611420443884367726898744893129925441968461508571425676305793800409 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1751379426478392429142273334366437677035408519879919802974468652528970881619698674600897854611420443884367726898744893129925441968461508571425676305793800409 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G021082E2AtanSeries.hi) = q11EdgeS000G021082E2AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G021082E2AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a854b90e55f31da3 : q11EdgeS000G021082E2AtanPositive.lo = N3.frac (532058295935650704216444521127725073773083982123431133100927214157332974924787892164957385224236209221240589339800015787413939548873816939347594296013514100926603264944971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G021082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eb35a8162d4c971b : q11EdgeS000G021082E2AtanPositive.hi = N3.frac (532058295935980283650969867427479895447844302705694136432391536726638188622815067175722590959615672663749779276061225504301440213459593889518254452488495040968255895868597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G021082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082E2AtanPositive_exact : atanP q11EdgeS000G021082E2AtanMagnitude = q11EdgeS000G021082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G021082E2AtanMagnitude q11EdgeS000G021082E2AtanReduced q11EdgeS000G021082E2AtanShifted q11EdgeS000G021082E2AtanPositive
    q11EdgeS000G021082E2AtanReduced_exact q11EdgeS000G021082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082E2AtanMagnitude = N3.frac (126817247062686338441) (11801935787500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11801935787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11801935787499999999 rfl
  have hInt7 : (1 : Int) * 11801935787500000000 < (126817247062686338441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 115015311275186338440 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G021082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G021082E2AtanShifted.lo = N3.frac (1751379426461112974979798781442768377155970867268472744349215107624347999891627431589060858142148712757560726406138206890845529164403329781428691539508340519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c9b9b5a3ecd3ebca
  have hBridge24 : q11EdgeS000G021082E2AtanShifted.hi = N3.frac (1751379426478392429142273334366437677035408519879919802974468652528970881619698674600897854611420443884367726898744893129925441968461508571425676305793800409) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_435360191486f4f1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1751379426478392429142273334366437677035408519879919802974468652528970881619698674600897854611420443884367726898744893129925441968461508571425676305793800409 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (532058295935650704216444521127725073773083982123431133100927214157332974924787892164957385224236209221240589339800015787413939548873816939347594296013514100926603264944971 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G021082E2AtanShifted.hi) = N3.frac (532058295935650704216444521127725073773083982123431133100927214157332974924787892164957385224236209221240589339800015787413939548873816939347594296013514100926603264944971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1751379426461112974979798781442768377155970867268472744349215107624347999891627431589060858142148712757560726406138206890845529164403329781428691539508340519 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (532058295935980283650969867427479895447844302705694136432391536726638188622815067175722590959615672663749779276061225504301440213459593889518254452488495040968255895868597 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G021082E2AtanShifted.lo) = N3.frac (532058295935980283650969867427479895447844302705694136432391536726638188622815067175722590959615672663749779276061225504301440213459593889518254452488495040968255895868597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G021082E2AtanPositive.lo = N3.frac (532058295935650704216444521127725073773083982123431133100927214157332974924787892164957385224236209221240589339800015787413939548873816939347594296013514100926603264944971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a854b90e55f31da3
  have hBridge46 : q11EdgeS000G021082E2AtanPositive.hi = N3.frac (532058295935980283650969867427479895447844302705694136432391536726638188622815067175722590959615672663749779276061225504301440213459593889518254452488495040968255895868597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eb35a8162d4c971b
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (532058295935650704216444521127725073773083982123431133100927214157332974924787892164957385224236209221240589339800015787413939548873816939347594296013514100926603264944971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (532058295935650704216444521127725073773083982123431133100927214157332974924787892164957385224236209221240589339800015787413939548873816939347594296013514100926603264944971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G021082E2AtanShifted.hi) = q11EdgeS000G021082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (532058295935980283650969867427479895447844302705694136432391536726638188622815067175722590959615672663749779276061225504301440213459593889518254452488495040968255895868597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (532058295935980283650969867427479895447844302705694136432391536726638188622815067175722590959615672663749779276061225504301440213459593889518254452488495040968255895868597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G021082E2AtanShifted.lo) = q11EdgeS000G021082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G021082E2AtanValue_exact : atanI q11EdgeS000G021082E2AtanArgument = q11EdgeS000G021082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G021082E2AtanArgument q11EdgeS000G021082E2AtanMagnitude q11EdgeS000G021082E2AtanPositive q11EdgeS000G021082E2AtanValue
    q11EdgeS000G021082E2AtanMagnitude_exact q11EdgeS000G021082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082E2AtanArgument = N3.frac (126817247062686338441) (11801935787500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11801935787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11801935787499999999 rfl
  have hInt7 : (0 : Int) * 11801935787500000000 ≤ (126817247062686338441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 126817247062686338441 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G021082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G021082E2AtanPositive.lo = N3.frac (532058295935650704216444521127725073773083982123431133100927214157332974924787892164957385224236209221240589339800015787413939548873816939347594296013514100926603264944971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a854b90e55f31da3
  have hBridge10 : q11EdgeS000G021082E2AtanPositive.hi = N3.frac (532058295935980283650969867427479895447844302705694136432391536726638188622815067175722590959615672663749779276061225504301440213459593889518254452488495040968255895868597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eb35a8162d4c971b
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1625079345204 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (532058295935650704216444521127725073773083982123431133100927214157332974924787892164957385224236209221240589339800015787413939548873816939347594296013514100926603264944971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 261098722401153060220441331313849873265967385880261811427331281357308565109106764213100608964644801517731324490213705709469791705808020741555204750797905742201263275114496 rfl
  have hInt13 : (532058295935650704216444521127725073773083982123431133100927214157332974924787892164957385224236209221240589339800015787413939548873816939347594296013514100926603264944971 : Int) * 1099511627776 < ((1625079345204 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 98886336028245647139773829559195057914693358660777869828222575273283102027242272224196513371342387834958350037437523291043370699244243736196708152677294257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G021082E2AtanPositive.lo) = N3.frac (1625079345204) 1099511627776 := root129_rdn_cert (1625079345204 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1625079345206 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (532058295935980283650969867427479895447844302705694136432391536726638188622815067175722590959615672663749779276061225504301440213459593889518254452488495040968255895868597 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 263490084508211476833748579761131480144897548060070316017687511208108613942039409226408449343421632822762033304446448695946040560559145906116451451094847210190240871350271 rfl
  have hInt17 : (532058295935980283650969867427479895447844302705694136432391536726638188622815067175722590959615672663749779276061225504301440213459593889518254452488495040968255895868597 : Int) * 1099511627776 ≤ (1625079345206 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 96494973921187230526466581111913451035763196480969365237866345422483053194309627210888672992565556529927641223204780304567121844493118571635461452380352789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G021082E2AtanPositive.hi) = N3.frac (1625079345206) 1099511627776 := root129_rup_cert (1625079345206 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G021082E2AtanValue.lo = N3.frac (406269836301) (274877906944) := rfl
  have hBridge20 : q11EdgeS000G021082E2AtanValue.hi = N3.frac (812539672603) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1625079345204 : Int) * 274877906944 = (406269836301 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G021082E2AtanPositive.lo) = q11EdgeS000G021082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1625079345206 : Int) * 549755813888 = (812539672603 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G021082E2AtanPositive.hi) = q11EdgeS000G021082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G021082E2 : EV := ⟨⟨((-196304204769 : Rat) / 274877906944), ((-785216819067 : Rat) / 1099511627776)⟩, ⟨((-1974321971003 : Rat) / 2199023255552), ((-987160985481 : Rat) / 1099511627776)⟩, ⟨((406269836301 : Rat) / 274877906944), ((812539672603 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G021082E2AtU_exact : edge q11EdgeS000G021082E2U q11EdgeS000G021082Y = q11EdgeS000G021082E2 := by
  refine q11Edge082_exact q11EdgeS000G021082E2U q11EdgeS000G021082Y q11EdgeS000G021082E2LogArgument q11EdgeS000G021082E2AtanArgument q11EdgeS000G021082E2LogValue q11EdgeS000G021082E2AtanValue q11EdgeS000G021082E2
    q11EdgeS000G021082E2LogArgument_exact q11EdgeS000G021082E2AtanArgument_exact q11EdgeS000G021082E2LogValue_exact q11EdgeS000G021082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082E2U = N3.frac (126817247062686338441) (312584993459824045000) := rfl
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
  have hInt18 : (0 : Int) * 312584993459824045000 ≤ (126817247062686338441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 126817247062686338441 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G021082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62516998691964809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62516998691964808 rfl
  have hInt22 : (0 : Int) * 62516998691964809 ≤ (2360387157500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2360387157500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G021082E2LogValue.lo = N3.frac (-1974321971003) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G021082E2LogValue.hi = N3.frac (-987160985481) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1974321971003 : Int) * (2199023255552 : Int) = (-1974321971003 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082E2LogValue.lo) = N3.frac (-1974321971003) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-987160985481 : Int) * (1099511627776 : Int) = (-987160985481 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082E2LogValue.hi) = N3.frac (-987160985481) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G021082E2AtanValue.lo = N3.frac (406269836301) (274877906944) := rfl
  have hBridge37 : q11EdgeS000G021082E2AtanValue.hi = N3.frac (812539672603) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1974321971003 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4173345226555 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082E2LogValue.lo) - (1 : Rat)) = N3.frac (-4173345226555) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (137476333990944579910597869568000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (126817247062686338441 : Int) * (-4173345226555 : Int) * (137476333990944579910597869568000 : Int) = (-105850430534781625077591710100151 : Int) * 312584993459824045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G021082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082E2LogValue.lo) - (1 : Rat))) = N3.frac (-105850430534781625077591710100151) (137476333990944579910597869568000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62516998691964809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (537016929652127265275772928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2360387157500000 : Int) * (406269836301 : Int) * (537016929652127265275772928 : Int) = (29967315752640865762734375 : Int) * 62516998691964809 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS000G021082Y * q11EdgeS000G021082E2AtanValue.lo) = N3.frac (29967315752640865762734375) (537016929652127265275772928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (137476333990944579910597869568000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (537016929652127265275772928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (137476333990944579910597869568000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-105850430534781625077591710100151 : Int) * 537016929652127265275772928 + (29967315752640865762734375 : Int) * 137476333990944579910597869568000) * (137476333990944579910597869568000 : Int) = (-98178797702105563442331710100151 : Int) * 137476333990944579910597869568000 * 537016929652127265275772928 := rfl
  have hBridge57 : ((q11EdgeS000G021082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082E2AtanValue.lo)) = N3.frac (-98178797702105563442331710100151) (137476333990944579910597869568000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-987160985481 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-2086672613257 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082E2LogValue.hi) - (1 : Rat)) = N3.frac (-2086672613257) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (343690834977361449776494673920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (126817247062686338441 : Int) * (-2086672613257 : Int) * (343690834977361449776494673920000 : Int) = (-264626076334354309129194205312337 : Int) * 312584993459824045000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G021082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082E2LogValue.hi) - (1 : Rat))) = N3.frac (-264626076334354309129194205312337) (343690834977361449776494673920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62516998691964809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1074033859304254530551545856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2360387157500000 : Int) * (812539672603 : Int) * (1074033859304254530551545856 : Int) = (59934631505355493624140625 : Int) * 62516998691964809 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G021082Y * q11EdgeS000G021082E2AtanValue.hi) = N3.frac (59934631505355493624140625) (1074033859304254530551545856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (343690834977361449776494673920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1074033859304254530551545856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (343690834977361449776494673920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-264626076334354309129194205312337 : Int) * 1074033859304254530551545856 + (59934631505355493624140625 : Int) * 343690834977361449776494673920000) * (343690834977361449776494673920000 : Int) = (-245446994252640551169469205312337 : Int) * 343690834977361449776494673920000 * 1074033859304254530551545856 := rfl
  have hBridge77 : ((q11EdgeS000G021082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082E2AtanValue.hi)) = N3.frac (-245446994252640551169469205312337) (343690834977361449776494673920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (137476333990944579910597869568000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-785216819076 : Int) * 137476333990944579910597869568000 ≤ (-98178797702105563442331710100151 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66582822938975126408536285773824 rfl
  have hInt80 : (-98178797702105563442331710100151 : Int) * 1099511627776 < ((-785216819076 : Int)+1) * 137476333990944579910597869568000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70893511051969453502061583794175 rfl
  have hBridge81 : (rdn ((q11EdgeS000G021082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082E2AtanValue.lo))) = N3.frac (-785216819076) 1099511627776 := root129_rdn_cert (-785216819076 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (343690834977361449776494673920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-785216819067 : Int)-1) * 343690834977361449776494673920000 < (-245446994252640551169469205312337 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 301342382619081043833496941887487 rfl
  have hInt84 : (-245446994252640551169469205312337 : Int) * 1099511627776 ≤ (-785216819067 : Int) * 343690834977361449776494673920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42348452358280405942997732032512 rfl
  have hBridge85 : (rup ((q11EdgeS000G021082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082E2AtanValue.hi))) = N3.frac (-785216819067) 1099511627776 := root129_rup_cert (-785216819067 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G021082E2.g.lo = N3.frac (-196304204769) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-785216819076 : Int) * 274877906944 = (-196304204769 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G021082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082E2AtanValue.lo))) = q11EdgeS000G021082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G021082E2.g.hi = N3.frac (-785216819067) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-785216819067 : Int) * 1099511627776 = (-785216819067 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G021082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082E2AtanValue.hi))) = q11EdgeS000G021082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G021082E2.l.lo = N3.frac (-1974321971003) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1974321971003 : Int) * 2199023255552 = (-1974321971003 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082E2LogValue.lo) = q11EdgeS000G021082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G021082E2.l.hi = N3.frac (-987160985481) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-987160985481 : Int) * 1099511627776 = (-987160985481 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082E2LogValue.hi) = q11EdgeS000G021082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G021082E2.a.lo = N3.frac (406269836301) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (406269836301 : Int) * 274877906944 = (406269836301 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS000G021082E2AtanValue.lo = q11EdgeS000G021082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G021082E2.a.hi = N3.frac (812539672603) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (812539672603 : Int) * 549755813888 = (812539672603 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G021082E2AtanValue.hi = q11EdgeS000G021082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G021082E2_exact : edge (q11EdgeS000G021082X - 2) q11EdgeS000G021082Y = q11EdgeS000G021082E2 := by
  rw [q11EdgeS000G021082E2U_exact]
  exact q11EdgeS000G021082E2AtU_exact

end Li2Lean.P0.Q11Data
end
