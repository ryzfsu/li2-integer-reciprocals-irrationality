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
def q11EdgeS000G021082F03U : Rat := ((1846034711091718585941 : Rat) / 312584993459824045000)
def q11EdgeS000G021082F03LogArgument : Rat := ((3407983440243817180835413745109016602855481 : Rat) / 97709378136278240986551522360162025000000)
def q11EdgeS000G021082F03AtanArgument : Rat := ((1846034711091718585941 : Rat) / 11801935787500000000)
theorem q11EdgeS000G021082F03U_exact : q11EdgeS000G021082X + frequencyEdge 3 = q11EdgeS000G021082F03U := by
  have hBridge1 : q11EdgeS000G021082X = N3.frac (751987233982334428441) (312584993459824045000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751987233982334428441 : Int) * 2 + (7 : Int) * 312584993459824045000) * (312584993459824045000 : Int) = (1846034711091718585941 : Int) * 312584993459824045000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G021082X + frequencyEdge 3) = N3.frac (1846034711091718585941) (312584993459824045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G021082F03U = N3.frac (1846034711091718585941) (312584993459824045000) := rfl
  have hInt9 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1846034711091718585941 : Int) * 312584993459824045000 = (1846034711091718585941 : Int) * 312584993459824045000 := rfl
  have hBridge12 : (q11EdgeS000G021082X + frequencyEdge 3) = q11EdgeS000G021082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G021082F03LogArgument_exact : q11EdgeS000G021082F03U ^ 2 + q11EdgeS000G021082Y ^ 2 = q11EdgeS000G021082F03LogArgument := by
  have hBridge1 : q11EdgeS000G021082F03U = N3.frac (1846034711091718585941) (312584993459824045000) := rfl
  have hInt2 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97709378136278240986551522360162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1846034711091718585941 : Int) * (1846034711091718585941 : Int) * (97709378136278240986551522360162025000000 : Int) = (3407844154555484907590257495109016602855481 : Int) * 312584993459824045000 * 312584993459824045000 := rfl
  have hBridge6 : (q11EdgeS000G021082F03U * q11EdgeS000G021082F03U) = N3.frac (3407844154555484907590257495109016602855481) (97709378136278240986551522360162025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F03U ^ 2) = (q11EdgeS000G021082F03U * q11EdgeS000G021082F03U) := pow_two q11EdgeS000G021082F03U
  have hBridge8 : (q11EdgeS000G021082F03U ^ 2) = N3.frac (3407844154555484907590257495109016602855481) (97709378136278240986551522360162025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((3407844154555484907590257495109016602855481 : Int) * 3908375125451129639462060894406481 + (5571427533290929806250000000000 : Int) * 97709378136278240986551522360162025000000) * (97709378136278240986551522360162025000000 : Int) = (3407983440243817180835413745109016602855481 : Int) * 97709378136278240986551522360162025000000 * 3908375125451129639462060894406481 := rfl
  have hBridge21 : ((q11EdgeS000G021082F03U ^ 2) + (q11EdgeS000G021082Y ^ 2)) = N3.frac (3407983440243817180835413745109016602855481) (97709378136278240986551522360162025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G021082F03LogArgument = N3.frac (3407983440243817180835413745109016602855481) (97709378136278240986551522360162025000000) := rfl
  have hInt23 : (97709378136278240986551522360162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97709378136278240986551522360162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3407983440243817180835413745109016602855481 : Int) * 97709378136278240986551522360162025000000 = (3407983440243817180835413745109016602855481 : Int) * 97709378136278240986551522360162025000000 := rfl
  have hBridge26 : ((q11EdgeS000G021082F03U ^ 2) + (q11EdgeS000G021082Y ^ 2)) = q11EdgeS000G021082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G021082F03AtanArgument_exact : q11EdgeS000G021082F03U / q11EdgeS000G021082Y = q11EdgeS000G021082F03AtanArgument := by
  have hBridge1 : q11EdgeS000G021082F03U = N3.frac (1846034711091718585941) (312584993459824045000) := rfl
  have hBridge2 : q11EdgeS000G021082Y = N3.frac (2360387157500000) (62516998691964809) := rfl
  have hInt3 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62516998691964809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11801935787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2360387157500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1846034711091718585941 : Int) * 62516998691964809 * (11801935787500000000 : Int) = (1846034711091718585941 : Int) * 312584993459824045000 * (2360387157500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G021082F03U / q11EdgeS000G021082Y) = N3.frac (1846034711091718585941) (11801935787500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G021082F03AtanArgument = N3.frac (1846034711091718585941) (11801935787500000000) := rfl
  have hInt10 : (11801935787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (11801935787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1846034711091718585941 : Int) * 11801935787500000000 = (1846034711091718585941 : Int) * 11801935787500000000 := rfl
  have hBridge13 : (q11EdgeS000G021082F03U / q11EdgeS000G021082Y) = q11EdgeS000G021082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G021082F03LogK : Int := 5
def q11EdgeS000G021082F03LogDown : Rat := ((599212796165 : Rat) / 549755813888)
def q11EdgeS000G021082F03LogUp : Rat := ((1198425592331 : Rat) / 1099511627776)
def q11EdgeS000G021082F03LogY : Rat := ((49456982277 : Rat) / 1148968610053)
theorem q11EdgeS000G021082F03LogK_exact : logRed q11EdgeS000G021082F03LogArgument = q11EdgeS000G021082F03LogK := by
  have hBridge1 : q11EdgeS000G021082F03LogArgument = N3.frac (3407983440243817180835413745109016602855481) (97709378136278240986551522360162025000000) := rfl
  have hInt2 : (97709378136278240986551522360162025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-41027414938153152179488863728672827057079 : Int) * 3407983440243817180835413745109016602855481 + (1430985984889040052650799005769693015594207 : Int) * 97709378136278240986551522360162025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G021082F03LogArgument.num = (3407983440243817180835413745109016602855481 : Int) ∧ q11EdgeS000G021082F03LogArgument.den = (97709378136278240986551522360162025000000 : Nat) := N3.canonical hInt2 (-41027414938153152179488863728672827057079) (1430985984889040052650799005769693015594207) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 3407983440243817180835413745109016602855481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3407983440243817180835413745109016602855481 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3407983440243817180835413745109016602855481 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97709378136278240986551522360162025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97709378136278240986551522360162025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97709378136278240986551522360162025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (97709378136278240986551522360162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3126700100360903711569648715525184800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3407983440243817180835413745109016602855481 : Int) * 1 * (3126700100360903711569648715525184800000000 : Int) = (3407983440243817180835413745109016602855481 : Int) * 97709378136278240986551522360162025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G021082F03LogArgument / pow2z (5 : Int)) = N3.frac (3407983440243817180835413745109016602855481) (3126700100360903711569648715525184800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3126700100360903711569648715525184800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3126700100360903711569648715525184799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3407983440243817180835413745109016602855481 : Int) * 3 ≤ (4 : Int) * 3126700100360903711569648715525184800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2282850080712163303772353626773689391433557 rfl
  have hBridge42 : (q11EdgeS000G021082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3126700100360903711569648715525184800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3126700100360903711569648715525184799999999 rfl
  have hInt45 : (2 : Int) * 3126700100360903711569648715525184800000000 ≤ (3407983440243817180835413745109016602855481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3970550120009644119366943804276680208566443 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G021082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 136 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G021082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G021082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3407983440243817180835413745109016602855481 : Int) - (Nat.log2 97709378136278240986551522360162025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G021082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS000G021082F03LogDown_exact : rdn (q11EdgeS000G021082F03LogArgument / pow2z q11EdgeS000G021082F03LogK) = q11EdgeS000G021082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G021082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G021082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G021082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082F03LogArgument = N3.frac (3407983440243817180835413745109016602855481) (97709378136278240986551522360162025000000) := rfl
  have hInt10 : (97709378136278240986551522360162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3126700100360903711569648715525184800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3407983440243817180835413745109016602855481 : Int) * 1 * (3126700100360903711569648715525184800000000 : Int) = (3407983440243817180835413745109016602855481 : Int) * 97709378136278240986551522360162025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082F03LogArgument / pow2z q11EdgeS000G021082F03LogK) = N3.frac (3407983440243817180835413745109016602855481) (3126700100360903711569648715525184800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3126700100360903711569648715525184800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1198425592330 : Int) * 3126700100360903711569648715525184800000000 ≤ (3407983440243817180835413745109016602855481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2845377508149382477965942607527059993440256 rfl
  have hInt18 : (3407983440243817180835413745109016602855481 : Int) * 1099511627776 < ((1198425592330 : Int)+1) * 3126700100360903711569648715525184800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 281322592211521233603706107998124806559743 rfl
  have hBridge19 : (rdn (q11EdgeS000G021082F03LogArgument / pow2z q11EdgeS000G021082F03LogK)) = N3.frac (1198425592330) 1099511627776 := root129_rdn_cert (1198425592330 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G021082F03LogDown = N3.frac (599212796165) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1198425592330 : Int) * 549755813888 = (599212796165 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G021082F03LogArgument / pow2z q11EdgeS000G021082F03LogK)) = q11EdgeS000G021082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G021082F03LogUp_exact : rup (q11EdgeS000G021082F03LogArgument / pow2z q11EdgeS000G021082F03LogK) = q11EdgeS000G021082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G021082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G021082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G021082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082F03LogArgument = N3.frac (3407983440243817180835413745109016602855481) (97709378136278240986551522360162025000000) := rfl
  have hInt10 : (97709378136278240986551522360162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3126700100360903711569648715525184800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3407983440243817180835413745109016602855481 : Int) * 1 * (3126700100360903711569648715525184800000000 : Int) = (3407983440243817180835413745109016602855481 : Int) * 97709378136278240986551522360162025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082F03LogArgument / pow2z q11EdgeS000G021082F03LogK) = N3.frac (3407983440243817180835413745109016602855481) (3126700100360903711569648715525184800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3126700100360903711569648715525184800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1198425592331 : Int)-1) * 3126700100360903711569648715525184800000000 < (3407983440243817180835413745109016602855481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2845377508149382477965942607527059993440255 rfl
  have hInt18 : (3407983440243817180835413745109016602855481 : Int) * 1099511627776 ≤ (1198425592331 : Int) * 3126700100360903711569648715525184800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 281322592211521233603706107998124806559744 rfl
  have hBridge19 : (rup (q11EdgeS000G021082F03LogArgument / pow2z q11EdgeS000G021082F03LogK)) = N3.frac (1198425592331) 1099511627776 := root129_rup_cert (1198425592331 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G021082F03LogUp = N3.frac (1198425592331) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1198425592331 : Int) * 1099511627776 = (1198425592331 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G021082F03LogArgument / pow2z q11EdgeS000G021082F03LogK)) = q11EdgeS000G021082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G021082F03LogY_exact : logCoordinate q11EdgeS000G021082F03LogDown = q11EdgeS000G021082F03LogY := by
  have hBridge1 : q11EdgeS000G021082F03LogDown = N3.frac (599212796165) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((599212796165 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (49456982277 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G021082F03LogDown - (1 : Rat)) = N3.frac (49456982277) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((599212796165 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1148968610053 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G021082F03LogDown + (1 : Rat)) = N3.frac (1148968610053) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1148968610053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1148968610053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (49456982277 : Int) * 549755813888 * (1148968610053 : Int) = (49456982277 : Int) * 549755813888 * (1148968610053 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G021082F03LogDown - (1 : Rat)) / (q11EdgeS000G021082F03LogDown + (1 : Rat))) = N3.frac (49456982277) (1148968610053) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G021082F03LogDown = ((q11EdgeS000G021082F03LogDown - (1 : Rat)) / (q11EdgeS000G021082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G021082F03LogDown = N3.frac (49456982277) (1148968610053) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G021082F03LogY = N3.frac (49456982277) (1148968610053) := rfl
  have hInt23 : (1148968610053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1148968610053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49456982277 : Int) * 1148968610053 = (49456982277 : Int) * 1148968610053 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G021082F03LogDown = q11EdgeS000G021082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G021082F03LogH0 : Rat := ((1544581435010300181513102236686737511590758674531462932262159518577902021646330913974687689524866814191949033434055923025068 : Rat) / 1543627006966401579011060491070267701519006477969038193352288978654995428995661948003050748039881846067894092689896973023865)
def q11EdgeS000G021082F03LogH1 : Rat := ((1170601886178534555998082181129767178746036311280098045440549482579726023599081903486222400210286721 : Rat) / 3507900733826743026324294354517475119961922691736738389392076261395329843509377190333788341531921955)
def q11EdgeS000G021082F03LogH2 : Rat := ((177384197823611532471011327104934059045728190229861964494771954575937906528 : Rat) / 885747046321421750122949692546965339827604705490747566217550591707405334665)
def q11EdgeS000G021082F03LogH3 : Rat := ((19197810469390027217737068383204869659914082167111 : Rat) / 134190997339528261173829980874692618239355706327037)
def q11EdgeS000G021082F03LogH4 : Rat := ((14543431473621877928233460 : Rat) / 130692757821825154493618091)
def q11EdgeS000G021082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G021082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G021082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G021082F03LogP1 : Rat := ((2445993095947492104729 : Rat) / 1320128866887122772662809)
def q11EdgeS000G021082F03LogP2 : Rat := ((5982882225422797317366042981033790304163441 : Rat) / 1742740225188678716543246504866137899212411770481)
def q11EdgeS000G021082F03LogP3 : Rat := ((14634088617251129365973434381211794092275709841000146804705012489 : Rat) / 2300641678756939610708960240381728155396375858417526146019611926512741129)
def q11EdgeS000G021082F03LogP4 : Rat := ((35794879723280043734872722311198074740023113625318387336906501094370699858178840960481 : Rat) / 3037143492490686602878176930318160277023309689815357912893572520688597267107685879076873022971361)
def q11EdgeS000G021082F03LogP5 : Rat := ((87554028673413863654328703214880657708957477228966342025569576658030277165211360526814305705234898602214649 : Rat) / 4009420797315328776652105171611084939010406436283216086629322022480507607780940124683248696207485314462062578415316813049)
def q11EdgeS000G021082F03LogP6 : Rat := ((214156549657559071481035592363430128325832972075883345797986907998522237569789779254816693745916584088042029911803912921645975121 : Rat) / 5292952134033549316825215688394437124164653564642397599217681155358057475590473788591994849701072437338605716063912038635658826421112373368194641)
theorem q11EdgeS000G021082F03LogH6_exact : hsum (q11EdgeS000G021082F03LogY ^ 2) 6 0 = q11EdgeS000G021082F03LogH6 := by
  have hBridge1 : q11EdgeS000G021082F03LogY = N3.frac (49456982277) (1148968610053) := rfl
  have hInt2 : (1148968610053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148968610053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1320128866887122772662809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49456982277 : Int) * (49456982277 : Int) * (1320128866887122772662809 : Int) = (2445993095947492104729 : Int) * 1148968610053 * 1148968610053 := rfl
  have hBridge6 : (q11EdgeS000G021082F03LogY * q11EdgeS000G021082F03LogY) = N3.frac (2445993095947492104729) (1320128866887122772662809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F03LogY ^ 2) = (q11EdgeS000G021082F03LogY * q11EdgeS000G021082F03LogY) := pow_two q11EdgeS000G021082F03LogY
  have hBridge8 : (q11EdgeS000G021082F03LogY ^ 2) = N3.frac (2445993095947492104729) (1320128866887122772662809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G021082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G021082F03LogH5_exact : hsum (q11EdgeS000G021082F03LogY ^ 2) 5 1 = q11EdgeS000G021082F03LogH5 := by
  have hBridge1 : q11EdgeS000G021082F03LogY = N3.frac (49456982277) (1148968610053) := rfl
  have hInt2 : (1148968610053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148968610053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1320128866887122772662809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49456982277 : Int) * (49456982277 : Int) * (1320128866887122772662809 : Int) = (2445993095947492104729 : Int) * 1148968610053 * 1148968610053 := rfl
  have hBridge6 : (q11EdgeS000G021082F03LogY * q11EdgeS000G021082F03LogY) = N3.frac (2445993095947492104729) (1320128866887122772662809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F03LogY ^ 2) = (q11EdgeS000G021082F03LogY * q11EdgeS000G021082F03LogY) := pow_two q11EdgeS000G021082F03LogY
  have hBridge8 : (q11EdgeS000G021082F03LogY ^ 2) = N3.frac (2445993095947492104729) (1320128866887122772662809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1320128866887122772662809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2445993095947492104729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1320128866887122772662809 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G021082F03LogY ^ 2) * q11EdgeS000G021082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G021082F03LogY ^ 2) * q11EdgeS000G021082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G021082F03LogY ^ 2) * q11EdgeS000G021082F03LogH6)) = q11EdgeS000G021082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082F03LogY ^ 2) 5 0 q11EdgeS000G021082F03LogH6 q11EdgeS000G021082F03LogH5 q11EdgeS000G021082F03LogH6_exact hBridge32
theorem q11EdgeS000G021082F03LogH4_exact : hsum (q11EdgeS000G021082F03LogY ^ 2) 4 2 = q11EdgeS000G021082F03LogH4 := by
  have hBridge1 : q11EdgeS000G021082F03LogY = N3.frac (49456982277) (1148968610053) := rfl
  have hInt2 : (1148968610053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148968610053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1320128866887122772662809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49456982277 : Int) * (49456982277 : Int) * (1320128866887122772662809 : Int) = (2445993095947492104729 : Int) * 1148968610053 * 1148968610053 := rfl
  have hBridge6 : (q11EdgeS000G021082F03LogY * q11EdgeS000G021082F03LogY) = N3.frac (2445993095947492104729) (1320128866887122772662809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F03LogY ^ 2) = (q11EdgeS000G021082F03LogY * q11EdgeS000G021082F03LogY) := pow_two q11EdgeS000G021082F03LogY
  have hBridge8 : (q11EdgeS000G021082F03LogY ^ 2) = N3.frac (2445993095947492104729) (1320128866887122772662809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082F03LogH4 = N3.frac (14543431473621877928233460) (130692757821825154493618091) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1320128866887122772662809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14521417535758350499290899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2445993095947492104729 : Int) * (1 : Int) * (14521417535758350499290899 : Int) = (2445993095947492104729 : Int) * 1320128866887122772662809 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G021082F03LogY ^ 2) * q11EdgeS000G021082F03LogH5) = N3.frac (2445993095947492104729) (14521417535758350499290899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14521417535758350499290899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (130692757821825154493618091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14521417535758350499290899 + (2445993095947492104729 : Int) * 9) * (130692757821825154493618091 : Int) = (14543431473621877928233460 : Int) * 9 * 14521417535758350499290899 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G021082F03LogY ^ 2) * q11EdgeS000G021082F03LogH5)) = N3.frac (14543431473621877928233460) (130692757821825154493618091) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (130692757821825154493618091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (130692757821825154493618091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14543431473621877928233460 : Int) * 130692757821825154493618091 = (14543431473621877928233460 : Int) * 130692757821825154493618091 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G021082F03LogY ^ 2) * q11EdgeS000G021082F03LogH5)) = q11EdgeS000G021082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082F03LogY ^ 2) 4 1 q11EdgeS000G021082F03LogH5 q11EdgeS000G021082F03LogH4 q11EdgeS000G021082F03LogH5_exact hBridge32
theorem q11EdgeS000G021082F03LogH3_exact : hsum (q11EdgeS000G021082F03LogY ^ 2) 3 3 = q11EdgeS000G021082F03LogH3 := by
  have hBridge1 : q11EdgeS000G021082F03LogY = N3.frac (49456982277) (1148968610053) := rfl
  have hInt2 : (1148968610053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148968610053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1320128866887122772662809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49456982277 : Int) * (49456982277 : Int) * (1320128866887122772662809 : Int) = (2445993095947492104729 : Int) * 1148968610053 * 1148968610053 := rfl
  have hBridge6 : (q11EdgeS000G021082F03LogY * q11EdgeS000G021082F03LogY) = N3.frac (2445993095947492104729) (1320128866887122772662809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F03LogY ^ 2) = (q11EdgeS000G021082F03LogY * q11EdgeS000G021082F03LogY) := pow_two q11EdgeS000G021082F03LogY
  have hBridge8 : (q11EdgeS000G021082F03LogY ^ 2) = N3.frac (2445993095947492104729) (1320128866887122772662809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082F03LogH3 = N3.frac (19197810469390027217737068383204869659914082167111) (134190997339528261173829980874692618239355706327037) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082F03LogH4 = N3.frac (14543431473621877928233460) (130692757821825154493618091) := rfl
  have hInt19 : (1320128866887122772662809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (130692757821825154493618091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19170142477075465881975711553527516891336529475291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2445993095947492104729 : Int) * (14543431473621877928233460 : Int) * (19170142477075465881975711553527516891336529475291 : Int) = (3952570330651619394479547096764681225364670260 : Int) * 1320128866887122772662809 * 130692757821825154493618091 := rfl
  have hBridge23 : ((q11EdgeS000G021082F03LogY ^ 2) * q11EdgeS000G021082F03LogH4) = N3.frac (3952570330651619394479547096764681225364670260) (19170142477075465881975711553527516891336529475291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19170142477075465881975711553527516891336529475291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (134190997339528261173829980874692618239355706327037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19170142477075465881975711553527516891336529475291 + (3952570330651619394479547096764681225364670260 : Int) * 7) * (134190997339528261173829980874692618239355706327037 : Int) = (19197810469390027217737068383204869659914082167111 : Int) * 7 * 19170142477075465881975711553527516891336529475291 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G021082F03LogY ^ 2) * q11EdgeS000G021082F03LogH4)) = N3.frac (19197810469390027217737068383204869659914082167111) (134190997339528261173829980874692618239355706327037) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (134190997339528261173829980874692618239355706327037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (134190997339528261173829980874692618239355706327037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19197810469390027217737068383204869659914082167111 : Int) * 134190997339528261173829980874692618239355706327037 = (19197810469390027217737068383204869659914082167111 : Int) * 134190997339528261173829980874692618239355706327037 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G021082F03LogY ^ 2) * q11EdgeS000G021082F03LogH4)) = q11EdgeS000G021082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082F03LogY ^ 2) 3 2 q11EdgeS000G021082F03LogH4 q11EdgeS000G021082F03LogH3 q11EdgeS000G021082F03LogH4_exact hBridge32
theorem q11EdgeS000G021082F03LogH2_exact : hsum (q11EdgeS000G021082F03LogY ^ 2) 2 4 = q11EdgeS000G021082F03LogH2 := by
  have hBridge1 : q11EdgeS000G021082F03LogY = N3.frac (49456982277) (1148968610053) := rfl
  have hInt2 : (1148968610053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148968610053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1320128866887122772662809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49456982277 : Int) * (49456982277 : Int) * (1320128866887122772662809 : Int) = (2445993095947492104729 : Int) * 1148968610053 * 1148968610053 := rfl
  have hBridge6 : (q11EdgeS000G021082F03LogY * q11EdgeS000G021082F03LogY) = N3.frac (2445993095947492104729) (1320128866887122772662809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F03LogY ^ 2) = (q11EdgeS000G021082F03LogY * q11EdgeS000G021082F03LogY) := pow_two q11EdgeS000G021082F03LogY
  have hBridge8 : (q11EdgeS000G021082F03LogY ^ 2) = N3.frac (2445993095947492104729) (1320128866887122772662809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082F03LogH2 = N3.frac (177384197823611532471011327104934059045728190229861964494771954575937906528) (885747046321421750122949692546965339827604705490747566217550591707405334665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082F03LogH3 = N3.frac (19197810469390027217737068383204869659914082167111) (134190997339528261173829980874692618239355706327037) := rfl
  have hInt19 : (1320128866887122772662809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (134190997339528261173829980874692618239355706327037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (177149409264284350024589938509393067965520941098149513243510118341481066933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2445993095947492104729 : Int) * (19197810469390027217737068383204869659914082167111 : Int) * (177149409264284350024589938509393067965520941098149513243510118341481066933 : Int) = (46957711865436489284277719108198216041449826342490250252367246891367919 : Int) * 1320128866887122772662809 * 134190997339528261173829980874692618239355706327037 := rfl
  have hBridge23 : ((q11EdgeS000G021082F03LogY ^ 2) * q11EdgeS000G021082F03LogH3) = N3.frac (46957711865436489284277719108198216041449826342490250252367246891367919) (177149409264284350024589938509393067965520941098149513243510118341481066933) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (177149409264284350024589938509393067965520941098149513243510118341481066933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (885747046321421750122949692546965339827604705490747566217550591707405334665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 177149409264284350024589938509393067965520941098149513243510118341481066933 + (46957711865436489284277719108198216041449826342490250252367246891367919 : Int) * 5) * (885747046321421750122949692546965339827604705490747566217550591707405334665 : Int) = (177384197823611532471011327104934059045728190229861964494771954575937906528 : Int) * 5 * 177149409264284350024589938509393067965520941098149513243510118341481066933 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G021082F03LogY ^ 2) * q11EdgeS000G021082F03LogH3)) = N3.frac (177384197823611532471011327104934059045728190229861964494771954575937906528) (885747046321421750122949692546965339827604705490747566217550591707405334665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (885747046321421750122949692546965339827604705490747566217550591707405334665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (885747046321421750122949692546965339827604705490747566217550591707405334665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (177384197823611532471011327104934059045728190229861964494771954575937906528 : Int) * 885747046321421750122949692546965339827604705490747566217550591707405334665 = (177384197823611532471011327104934059045728190229861964494771954575937906528 : Int) * 885747046321421750122949692546965339827604705490747566217550591707405334665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G021082F03LogY ^ 2) * q11EdgeS000G021082F03LogH3)) = q11EdgeS000G021082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082F03LogY ^ 2) 2 3 q11EdgeS000G021082F03LogH3 q11EdgeS000G021082F03LogH2 q11EdgeS000G021082F03LogH3_exact hBridge32
theorem q11EdgeS000G021082F03LogH1_exact : hsum (q11EdgeS000G021082F03LogY ^ 2) 1 5 = q11EdgeS000G021082F03LogH1 := by
  have hBridge1 : q11EdgeS000G021082F03LogY = N3.frac (49456982277) (1148968610053) := rfl
  have hInt2 : (1148968610053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148968610053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1320128866887122772662809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49456982277 : Int) * (49456982277 : Int) * (1320128866887122772662809 : Int) = (2445993095947492104729 : Int) * 1148968610053 * 1148968610053 := rfl
  have hBridge6 : (q11EdgeS000G021082F03LogY * q11EdgeS000G021082F03LogY) = N3.frac (2445993095947492104729) (1320128866887122772662809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F03LogY ^ 2) = (q11EdgeS000G021082F03LogY * q11EdgeS000G021082F03LogY) := pow_two q11EdgeS000G021082F03LogY
  have hBridge8 : (q11EdgeS000G021082F03LogY ^ 2) = N3.frac (2445993095947492104729) (1320128866887122772662809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082F03LogH1 = N3.frac (1170601886178534555998082181129767178746036311280098045440549482579726023599081903486222400210286721) (3507900733826743026324294354517475119961922691736738389392076261395329843509377190333788341531921955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082F03LogH2 = N3.frac (177384197823611532471011327104934059045728190229861964494771954575937906528) (885747046321421750122949692546965339827604705490747566217550591707405334665) := rfl
  have hInt19 : (1320128866887122772662809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (885747046321421750122949692546965339827604705490747566217550591707405334665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1169300244608914342108098118172491706653974230578912796464025420465109947836459063444596113843973985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2445993095947492104729 : Int) * (177384197823611532471011327104934059045728190229861964494771954575937906528 : Int) * (1169300244608914342108098118172491706653974230578912796464025420465109947836459063444596113843973985 : Int) = (433880523206737963328020985758490697354026900395082992174687371538691920874280013875428788770912 : Int) * 1320128866887122772662809 * 885747046321421750122949692546965339827604705490747566217550591707405334665 := rfl
  have hBridge23 : ((q11EdgeS000G021082F03LogY ^ 2) * q11EdgeS000G021082F03LogH2) = N3.frac (433880523206737963328020985758490697354026900395082992174687371538691920874280013875428788770912) (1169300244608914342108098118172491706653974230578912796464025420465109947836459063444596113843973985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1169300244608914342108098118172491706653974230578912796464025420465109947836459063444596113843973985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3507900733826743026324294354517475119961922691736738389392076261395329843509377190333788341531921955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1169300244608914342108098118172491706653974230578912796464025420465109947836459063444596113843973985 + (433880523206737963328020985758490697354026900395082992174687371538691920874280013875428788770912 : Int) * 3) * (3507900733826743026324294354517475119961922691736738389392076261395329843509377190333788341531921955 : Int) = (1170601886178534555998082181129767178746036311280098045440549482579726023599081903486222400210286721 : Int) * 3 * 1169300244608914342108098118172491706653974230578912796464025420465109947836459063444596113843973985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G021082F03LogY ^ 2) * q11EdgeS000G021082F03LogH2)) = N3.frac (1170601886178534555998082181129767178746036311280098045440549482579726023599081903486222400210286721) (3507900733826743026324294354517475119961922691736738389392076261395329843509377190333788341531921955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3507900733826743026324294354517475119961922691736738389392076261395329843509377190333788341531921955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3507900733826743026324294354517475119961922691736738389392076261395329843509377190333788341531921955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1170601886178534555998082181129767178746036311280098045440549482579726023599081903486222400210286721 : Int) * 3507900733826743026324294354517475119961922691736738389392076261395329843509377190333788341531921955 = (1170601886178534555998082181129767178746036311280098045440549482579726023599081903486222400210286721 : Int) * 3507900733826743026324294354517475119961922691736738389392076261395329843509377190333788341531921955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G021082F03LogY ^ 2) * q11EdgeS000G021082F03LogH2)) = q11EdgeS000G021082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082F03LogY ^ 2) 1 4 q11EdgeS000G021082F03LogH2 q11EdgeS000G021082F03LogH1 q11EdgeS000G021082F03LogH2_exact hBridge32
theorem q11EdgeS000G021082F03LogH0_exact : hsum (q11EdgeS000G021082F03LogY ^ 2) 0 6 = q11EdgeS000G021082F03LogH0 := by
  have hBridge1 : q11EdgeS000G021082F03LogY = N3.frac (49456982277) (1148968610053) := rfl
  have hInt2 : (1148968610053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148968610053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1320128866887122772662809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49456982277 : Int) * (49456982277 : Int) * (1320128866887122772662809 : Int) = (2445993095947492104729 : Int) * 1148968610053 * 1148968610053 := rfl
  have hBridge6 : (q11EdgeS000G021082F03LogY * q11EdgeS000G021082F03LogY) = N3.frac (2445993095947492104729) (1320128866887122772662809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F03LogY ^ 2) = (q11EdgeS000G021082F03LogY * q11EdgeS000G021082F03LogY) := pow_two q11EdgeS000G021082F03LogY
  have hBridge8 : (q11EdgeS000G021082F03LogY ^ 2) = N3.frac (2445993095947492104729) (1320128866887122772662809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082F03LogH0 = N3.frac (1544581435010300181513102236686737511590758674531462932262159518577902021646330913974687689524866814191949033434055923025068) (1543627006966401579011060491070267701519006477969038193352288978654995428995661948003050748039881846067894092689896973023865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082F03LogH1 = N3.frac (1170601886178534555998082181129767178746036311280098045440549482579726023599081903486222400210286721) (3507900733826743026324294354517475119961922691736738389392076261395329843509377190333788341531921955) := rfl
  have hInt19 : (1320128866887122772662809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3507900733826743026324294354517475119961922691736738389392076261395329843509377190333788341531921955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1543627006966401579011060491070267701519006477969038193352288978654995428995661948003050748039881846067894092689896973023865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2445993095947492104729 : Int) * (1170601886178534555998082181129767178746036311280098045440549482579726023599081903486222400210286721 : Int) * (1543627006966401579011060491070267701519006477969038193352288978654995428995661948003050748039881846067894092689896973023865 : Int) = (954428043898602502041745616469810071752196562424738909870539922906592650668965971636941484984968124054940744158950001203 : Int) * 1320128866887122772662809 * 3507900733826743026324294354517475119961922691736738389392076261395329843509377190333788341531921955 := rfl
  have hBridge23 : ((q11EdgeS000G021082F03LogY ^ 2) * q11EdgeS000G021082F03LogH1) = N3.frac (954428043898602502041745616469810071752196562424738909870539922906592650668965971636941484984968124054940744158950001203) (1543627006966401579011060491070267701519006477969038193352288978654995428995661948003050748039881846067894092689896973023865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1543627006966401579011060491070267701519006477969038193352288978654995428995661948003050748039881846067894092689896973023865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1543627006966401579011060491070267701519006477969038193352288978654995428995661948003050748039881846067894092689896973023865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1543627006966401579011060491070267701519006477969038193352288978654995428995661948003050748039881846067894092689896973023865 + (954428043898602502041745616469810071752196562424738909870539922906592650668965971636941484984968124054940744158950001203 : Int) * 1) * (1543627006966401579011060491070267701519006477969038193352288978654995428995661948003050748039881846067894092689896973023865 : Int) = (1544581435010300181513102236686737511590758674531462932262159518577902021646330913974687689524866814191949033434055923025068 : Int) * 1 * 1543627006966401579011060491070267701519006477969038193352288978654995428995661948003050748039881846067894092689896973023865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G021082F03LogY ^ 2) * q11EdgeS000G021082F03LogH1)) = N3.frac (1544581435010300181513102236686737511590758674531462932262159518577902021646330913974687689524866814191949033434055923025068) (1543627006966401579011060491070267701519006477969038193352288978654995428995661948003050748039881846067894092689896973023865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1543627006966401579011060491070267701519006477969038193352288978654995428995661948003050748039881846067894092689896973023865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1543627006966401579011060491070267701519006477969038193352288978654995428995661948003050748039881846067894092689896973023865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1544581435010300181513102236686737511590758674531462932262159518577902021646330913974687689524866814191949033434055923025068 : Int) * 1543627006966401579011060491070267701519006477969038193352288978654995428995661948003050748039881846067894092689896973023865 = (1544581435010300181513102236686737511590758674531462932262159518577902021646330913974687689524866814191949033434055923025068 : Int) * 1543627006966401579011060491070267701519006477969038193352288978654995428995661948003050748039881846067894092689896973023865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G021082F03LogY ^ 2) * q11EdgeS000G021082F03LogH1)) = q11EdgeS000G021082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082F03LogY ^ 2) 0 5 q11EdgeS000G021082F03LogH1 q11EdgeS000G021082F03LogH0 q11EdgeS000G021082F03LogH1_exact hBridge32
theorem q11EdgeS000G021082F03LogP0_exact : (q11EdgeS000G021082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G021082F03LogP0 := by
  have hBridge1 : q11EdgeS000G021082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G021082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G021082F03LogP1_exact : (q11EdgeS000G021082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G021082F03LogP1 := by
  have hBridge1 : q11EdgeS000G021082F03LogP1 = N3.frac (2445993095947492104729) (1320128866887122772662809) := rfl
  have hBridge2 : q11EdgeS000G021082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G021082F03LogY = N3.frac (49456982277) (1148968610053) := rfl
  have hInt4 : (1148968610053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148968610053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1320128866887122772662809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49456982277 : Int) * (49456982277 : Int) * (1320128866887122772662809 : Int) = (2445993095947492104729 : Int) * 1148968610053 * 1148968610053 := rfl
  have hBridge8 : (q11EdgeS000G021082F03LogY * q11EdgeS000G021082F03LogY) = N3.frac (2445993095947492104729) (1320128866887122772662809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082F03LogY ^ 2) = (q11EdgeS000G021082F03LogY * q11EdgeS000G021082F03LogY) := pow_two q11EdgeS000G021082F03LogY
  have hBridge10 : (q11EdgeS000G021082F03LogY ^ 2) = N3.frac (2445993095947492104729) (1320128866887122772662809) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1320128866887122772662809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1320128866887122772662809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2445993095947492104729 : Int) * (1320128866887122772662809 : Int) = (2445993095947492104729 : Int) * 1 * 1320128866887122772662809 := rfl
  have hBridge15 : (q11EdgeS000G021082F03LogP0 * (q11EdgeS000G021082F03LogY ^ 2)) = N3.frac (2445993095947492104729) (1320128866887122772662809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1320128866887122772662809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1320128866887122772662809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2445993095947492104729 : Int) * 1320128866887122772662809 = (2445993095947492104729 : Int) * 1320128866887122772662809 := rfl
  have hBridge19 : (q11EdgeS000G021082F03LogP0 * (q11EdgeS000G021082F03LogY ^ 2)) = q11EdgeS000G021082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082F03LogY ^ 2) 0 q11EdgeS000G021082F03LogP0 q11EdgeS000G021082F03LogP1 q11EdgeS000G021082F03LogP0_exact hBridge19
theorem q11EdgeS000G021082F03LogP2_exact : (q11EdgeS000G021082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G021082F03LogP2 := by
  have hBridge1 : q11EdgeS000G021082F03LogP2 = N3.frac (5982882225422797317366042981033790304163441) (1742740225188678716543246504866137899212411770481) := rfl
  have hBridge2 : q11EdgeS000G021082F03LogP1 = N3.frac (2445993095947492104729) (1320128866887122772662809) := rfl
  have hBridge3 : q11EdgeS000G021082F03LogY = N3.frac (49456982277) (1148968610053) := rfl
  have hInt4 : (1148968610053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148968610053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1320128866887122772662809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49456982277 : Int) * (49456982277 : Int) * (1320128866887122772662809 : Int) = (2445993095947492104729 : Int) * 1148968610053 * 1148968610053 := rfl
  have hBridge8 : (q11EdgeS000G021082F03LogY * q11EdgeS000G021082F03LogY) = N3.frac (2445993095947492104729) (1320128866887122772662809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082F03LogY ^ 2) = (q11EdgeS000G021082F03LogY * q11EdgeS000G021082F03LogY) := pow_two q11EdgeS000G021082F03LogY
  have hBridge10 : (q11EdgeS000G021082F03LogY ^ 2) = N3.frac (2445993095947492104729) (1320128866887122772662809) := hBridge9.trans hBridge8
  have hInt11 : (1320128866887122772662809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1320128866887122772662809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1742740225188678716543246504866137899212411770481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2445993095947492104729 : Int) * (2445993095947492104729 : Int) * (1742740225188678716543246504866137899212411770481 : Int) = (5982882225422797317366042981033790304163441 : Int) * 1320128866887122772662809 * 1320128866887122772662809 := rfl
  have hBridge15 : (q11EdgeS000G021082F03LogP1 * (q11EdgeS000G021082F03LogY ^ 2)) = N3.frac (5982882225422797317366042981033790304163441) (1742740225188678716543246504866137899212411770481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1742740225188678716543246504866137899212411770481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1742740225188678716543246504866137899212411770481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5982882225422797317366042981033790304163441 : Int) * 1742740225188678716543246504866137899212411770481 = (5982882225422797317366042981033790304163441 : Int) * 1742740225188678716543246504866137899212411770481 := rfl
  have hBridge19 : (q11EdgeS000G021082F03LogP1 * (q11EdgeS000G021082F03LogY ^ 2)) = q11EdgeS000G021082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082F03LogY ^ 2) 1 q11EdgeS000G021082F03LogP1 q11EdgeS000G021082F03LogP2 q11EdgeS000G021082F03LogP1_exact hBridge19
theorem q11EdgeS000G021082F03LogP3_exact : (q11EdgeS000G021082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G021082F03LogP3 := by
  have hBridge1 : q11EdgeS000G021082F03LogP3 = N3.frac (14634088617251129365973434381211794092275709841000146804705012489) (2300641678756939610708960240381728155396375858417526146019611926512741129) := rfl
  have hBridge2 : q11EdgeS000G021082F03LogP2 = N3.frac (5982882225422797317366042981033790304163441) (1742740225188678716543246504866137899212411770481) := rfl
  have hBridge3 : q11EdgeS000G021082F03LogY = N3.frac (49456982277) (1148968610053) := rfl
  have hInt4 : (1148968610053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148968610053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1320128866887122772662809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49456982277 : Int) * (49456982277 : Int) * (1320128866887122772662809 : Int) = (2445993095947492104729 : Int) * 1148968610053 * 1148968610053 := rfl
  have hBridge8 : (q11EdgeS000G021082F03LogY * q11EdgeS000G021082F03LogY) = N3.frac (2445993095947492104729) (1320128866887122772662809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082F03LogY ^ 2) = (q11EdgeS000G021082F03LogY * q11EdgeS000G021082F03LogY) := pow_two q11EdgeS000G021082F03LogY
  have hBridge10 : (q11EdgeS000G021082F03LogY ^ 2) = N3.frac (2445993095947492104729) (1320128866887122772662809) := hBridge9.trans hBridge8
  have hInt11 : (1742740225188678716543246504866137899212411770481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1320128866887122772662809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2300641678756939610708960240381728155396375858417526146019611926512741129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5982882225422797317366042981033790304163441 : Int) * (2445993095947492104729 : Int) * (2300641678756939610708960240381728155396375858417526146019611926512741129 : Int) = (14634088617251129365973434381211794092275709841000146804705012489 : Int) * 1742740225188678716543246504866137899212411770481 * 1320128866887122772662809 := rfl
  have hBridge15 : (q11EdgeS000G021082F03LogP2 * (q11EdgeS000G021082F03LogY ^ 2)) = N3.frac (14634088617251129365973434381211794092275709841000146804705012489) (2300641678756939610708960240381728155396375858417526146019611926512741129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2300641678756939610708960240381728155396375858417526146019611926512741129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2300641678756939610708960240381728155396375858417526146019611926512741129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14634088617251129365973434381211794092275709841000146804705012489 : Int) * 2300641678756939610708960240381728155396375858417526146019611926512741129 = (14634088617251129365973434381211794092275709841000146804705012489 : Int) * 2300641678756939610708960240381728155396375858417526146019611926512741129 := rfl
  have hBridge19 : (q11EdgeS000G021082F03LogP2 * (q11EdgeS000G021082F03LogY ^ 2)) = q11EdgeS000G021082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082F03LogY ^ 2) 2 q11EdgeS000G021082F03LogP2 q11EdgeS000G021082F03LogP3 q11EdgeS000G021082F03LogP2_exact hBridge19
theorem q11EdgeS000G021082F03LogP4_exact : (q11EdgeS000G021082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G021082F03LogP4 := by
  have hBridge1 : q11EdgeS000G021082F03LogP4 = N3.frac (35794879723280043734872722311198074740023113625318387336906501094370699858178840960481) (3037143492490686602878176930318160277023309689815357912893572520688597267107685879076873022971361) := rfl
  have hBridge2 : q11EdgeS000G021082F03LogP3 = N3.frac (14634088617251129365973434381211794092275709841000146804705012489) (2300641678756939610708960240381728155396375858417526146019611926512741129) := rfl
  have hBridge3 : q11EdgeS000G021082F03LogY = N3.frac (49456982277) (1148968610053) := rfl
  have hInt4 : (1148968610053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148968610053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1320128866887122772662809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49456982277 : Int) * (49456982277 : Int) * (1320128866887122772662809 : Int) = (2445993095947492104729 : Int) * 1148968610053 * 1148968610053 := rfl
  have hBridge8 : (q11EdgeS000G021082F03LogY * q11EdgeS000G021082F03LogY) = N3.frac (2445993095947492104729) (1320128866887122772662809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082F03LogY ^ 2) = (q11EdgeS000G021082F03LogY * q11EdgeS000G021082F03LogY) := pow_two q11EdgeS000G021082F03LogY
  have hBridge10 : (q11EdgeS000G021082F03LogY ^ 2) = N3.frac (2445993095947492104729) (1320128866887122772662809) := hBridge9.trans hBridge8
  have hInt11 : (2300641678756939610708960240381728155396375858417526146019611926512741129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1320128866887122772662809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3037143492490686602878176930318160277023309689815357912893572520688597267107685879076873022971361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14634088617251129365973434381211794092275709841000146804705012489 : Int) * (2445993095947492104729 : Int) * (3037143492490686602878176930318160277023309689815357912893572520688597267107685879076873022971361 : Int) = (35794879723280043734872722311198074740023113625318387336906501094370699858178840960481 : Int) * 2300641678756939610708960240381728155396375858417526146019611926512741129 * 1320128866887122772662809 := rfl
  have hBridge15 : (q11EdgeS000G021082F03LogP3 * (q11EdgeS000G021082F03LogY ^ 2)) = N3.frac (35794879723280043734872722311198074740023113625318387336906501094370699858178840960481) (3037143492490686602878176930318160277023309689815357912893572520688597267107685879076873022971361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3037143492490686602878176930318160277023309689815357912893572520688597267107685879076873022971361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3037143492490686602878176930318160277023309689815357912893572520688597267107685879076873022971361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35794879723280043734872722311198074740023113625318387336906501094370699858178840960481 : Int) * 3037143492490686602878176930318160277023309689815357912893572520688597267107685879076873022971361 = (35794879723280043734872722311198074740023113625318387336906501094370699858178840960481 : Int) * 3037143492490686602878176930318160277023309689815357912893572520688597267107685879076873022971361 := rfl
  have hBridge19 : (q11EdgeS000G021082F03LogP3 * (q11EdgeS000G021082F03LogY ^ 2)) = q11EdgeS000G021082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082F03LogY ^ 2) 3 q11EdgeS000G021082F03LogP3 q11EdgeS000G021082F03LogP4 q11EdgeS000G021082F03LogP3_exact hBridge19
theorem q11EdgeS000G021082F03LogP5_exact : (q11EdgeS000G021082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G021082F03LogP5 := by
  have hBridge1 : q11EdgeS000G021082F03LogP5 = N3.frac (87554028673413863654328703214880657708957477228966342025569576658030277165211360526814305705234898602214649) (4009420797315328776652105171611084939010406436283216086629322022480507607780940124683248696207485314462062578415316813049) := rfl
  have hBridge2 : q11EdgeS000G021082F03LogP4 = N3.frac (35794879723280043734872722311198074740023113625318387336906501094370699858178840960481) (3037143492490686602878176930318160277023309689815357912893572520688597267107685879076873022971361) := rfl
  have hBridge3 : q11EdgeS000G021082F03LogY = N3.frac (49456982277) (1148968610053) := rfl
  have hInt4 : (1148968610053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148968610053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1320128866887122772662809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49456982277 : Int) * (49456982277 : Int) * (1320128866887122772662809 : Int) = (2445993095947492104729 : Int) * 1148968610053 * 1148968610053 := rfl
  have hBridge8 : (q11EdgeS000G021082F03LogY * q11EdgeS000G021082F03LogY) = N3.frac (2445993095947492104729) (1320128866887122772662809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082F03LogY ^ 2) = (q11EdgeS000G021082F03LogY * q11EdgeS000G021082F03LogY) := pow_two q11EdgeS000G021082F03LogY
  have hBridge10 : (q11EdgeS000G021082F03LogY ^ 2) = N3.frac (2445993095947492104729) (1320128866887122772662809) := hBridge9.trans hBridge8
  have hInt11 : (3037143492490686602878176930318160277023309689815357912893572520688597267107685879076873022971361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1320128866887122772662809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4009420797315328776652105171611084939010406436283216086629322022480507607780940124683248696207485314462062578415316813049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35794879723280043734872722311198074740023113625318387336906501094370699858178840960481 : Int) * (2445993095947492104729 : Int) * (4009420797315328776652105171611084939010406436283216086629322022480507607780940124683248696207485314462062578415316813049 : Int) = (87554028673413863654328703214880657708957477228966342025569576658030277165211360526814305705234898602214649 : Int) * 3037143492490686602878176930318160277023309689815357912893572520688597267107685879076873022971361 * 1320128866887122772662809 := rfl
  have hBridge15 : (q11EdgeS000G021082F03LogP4 * (q11EdgeS000G021082F03LogY ^ 2)) = N3.frac (87554028673413863654328703214880657708957477228966342025569576658030277165211360526814305705234898602214649) (4009420797315328776652105171611084939010406436283216086629322022480507607780940124683248696207485314462062578415316813049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4009420797315328776652105171611084939010406436283216086629322022480507607780940124683248696207485314462062578415316813049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4009420797315328776652105171611084939010406436283216086629322022480507607780940124683248696207485314462062578415316813049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (87554028673413863654328703214880657708957477228966342025569576658030277165211360526814305705234898602214649 : Int) * 4009420797315328776652105171611084939010406436283216086629322022480507607780940124683248696207485314462062578415316813049 = (87554028673413863654328703214880657708957477228966342025569576658030277165211360526814305705234898602214649 : Int) * 4009420797315328776652105171611084939010406436283216086629322022480507607780940124683248696207485314462062578415316813049 := rfl
  have hBridge19 : (q11EdgeS000G021082F03LogP4 * (q11EdgeS000G021082F03LogY ^ 2)) = q11EdgeS000G021082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082F03LogY ^ 2) 4 q11EdgeS000G021082F03LogP4 q11EdgeS000G021082F03LogP5 q11EdgeS000G021082F03LogP4_exact hBridge19
theorem q11EdgeS000G021082F03LogP6_exact : (q11EdgeS000G021082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G021082F03LogP6 := by
  have hBridge1 : q11EdgeS000G021082F03LogP6 = N3.frac (214156549657559071481035592363430128325832972075883345797986907998522237569789779254816693745916584088042029911803912921645975121) (5292952134033549316825215688394437124164653564642397599217681155358057475590473788591994849701072437338605716063912038635658826421112373368194641) := rfl
  have hBridge2 : q11EdgeS000G021082F03LogP5 = N3.frac (87554028673413863654328703214880657708957477228966342025569576658030277165211360526814305705234898602214649) (4009420797315328776652105171611084939010406436283216086629322022480507607780940124683248696207485314462062578415316813049) := rfl
  have hBridge3 : q11EdgeS000G021082F03LogY = N3.frac (49456982277) (1148968610053) := rfl
  have hInt4 : (1148968610053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148968610053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1320128866887122772662809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49456982277 : Int) * (49456982277 : Int) * (1320128866887122772662809 : Int) = (2445993095947492104729 : Int) * 1148968610053 * 1148968610053 := rfl
  have hBridge8 : (q11EdgeS000G021082F03LogY * q11EdgeS000G021082F03LogY) = N3.frac (2445993095947492104729) (1320128866887122772662809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082F03LogY ^ 2) = (q11EdgeS000G021082F03LogY * q11EdgeS000G021082F03LogY) := pow_two q11EdgeS000G021082F03LogY
  have hBridge10 : (q11EdgeS000G021082F03LogY ^ 2) = N3.frac (2445993095947492104729) (1320128866887122772662809) := hBridge9.trans hBridge8
  have hInt11 : (4009420797315328776652105171611084939010406436283216086629322022480507607780940124683248696207485314462062578415316813049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1320128866887122772662809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5292952134033549316825215688394437124164653564642397599217681155358057475590473788591994849701072437338605716063912038635658826421112373368194641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (87554028673413863654328703214880657708957477228966342025569576658030277165211360526814305705234898602214649 : Int) * (2445993095947492104729 : Int) * (5292952134033549316825215688394437124164653564642397599217681155358057475590473788591994849701072437338605716063912038635658826421112373368194641 : Int) = (214156549657559071481035592363430128325832972075883345797986907998522237569789779254816693745916584088042029911803912921645975121 : Int) * 4009420797315328776652105171611084939010406436283216086629322022480507607780940124683248696207485314462062578415316813049 * 1320128866887122772662809 := rfl
  have hBridge15 : (q11EdgeS000G021082F03LogP5 * (q11EdgeS000G021082F03LogY ^ 2)) = N3.frac (214156549657559071481035592363430128325832972075883345797986907998522237569789779254816693745916584088042029911803912921645975121) (5292952134033549316825215688394437124164653564642397599217681155358057475590473788591994849701072437338605716063912038635658826421112373368194641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5292952134033549316825215688394437124164653564642397599217681155358057475590473788591994849701072437338605716063912038635658826421112373368194641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5292952134033549316825215688394437124164653564642397599217681155358057475590473788591994849701072437338605716063912038635658826421112373368194641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (214156549657559071481035592363430128325832972075883345797986907998522237569789779254816693745916584088042029911803912921645975121 : Int) * 5292952134033549316825215688394437124164653564642397599217681155358057475590473788591994849701072437338605716063912038635658826421112373368194641 = (214156549657559071481035592363430128325832972075883345797986907998522237569789779254816693745916584088042029911803912921645975121 : Int) * 5292952134033549316825215688394437124164653564642397599217681155358057475590473788591994849701072437338605716063912038635658826421112373368194641 := rfl
  have hBridge19 : (q11EdgeS000G021082F03LogP5 * (q11EdgeS000G021082F03LogY ^ 2)) = q11EdgeS000G021082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082F03LogY ^ 2) 5 q11EdgeS000G021082F03LogP5 q11EdgeS000G021082F03LogP6 q11EdgeS000G021082F03LogP5_exact hBridge19
def q11EdgeS000G021082F03LogPositive : QI := ⟨((3905331695033 : Rat) / 1099511627776), ((3905331695035 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G021082F03LogPositive_exact : logPos q11EdgeS000G021082F03LogArgument q11EdgeS000G021082F03LogK = q11EdgeS000G021082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G021082F03LogArgument q11EdgeS000G021082F03LogK q11EdgeS000G021082F03LogDown q11EdgeS000G021082F03LogUp q11EdgeS000G021082F03LogY q11EdgeS000G021082F03LogH0 q11EdgeS000G021082F03LogP6 q11EdgeS000G021082F03LogPositive
    q11EdgeS000G021082F03LogDown_exact q11EdgeS000G021082F03LogUp_exact q11EdgeS000G021082F03LogY_exact q11EdgeS000G021082F03LogH0_exact q11EdgeS000G021082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082F03LogDown = N3.frac (599212796165) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G021082F03LogUp = N3.frac (1198425592331) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G021082F03LogY = N3.frac (49456982277) (1148968610053) := rfl
  have hBridge7 : q11EdgeS000G021082F03LogH0 = N3.frac (1544581435010300181513102236686737511590758674531462932262159518577902021646330913974687689524866814191949033434055923025068) (1543627006966401579011060491070267701519006477969038193352288978654995428995661948003050748039881846067894092689896973023865) := rfl
  have hBridge8 : q11EdgeS000G021082F03LogP6 = N3.frac (214156549657559071481035592363430128325832972075883345797986907998522237569789779254816693745916584088042029911803912921645975121) (5292952134033549316825215688394437124164653564642397599217681155358057475590473788591994849701072437338605716063912038635658826421112373368194641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (599212796165 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 599212796164 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G021082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1148968610053 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1148968610052 rfl
  have hInt15 : (0 : Int) * 1148968610053 ≤ (49456982277 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49456982277 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G021082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1148968610053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1543627006966401579011060491070267701519006477969038193352288978654995428995661948003050748039881846067894092689896973023865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1773578976634458970307362630738509099368911949753588779385249732371221083478214162163727576979004958886975979146720473051002205447914845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (49456982277 : Int) * (1544581435010300181513102236686737511590758674531462932262159518577902021646330913974687689524866814191949033434055923025068 : Int) * (1773578976634458970307362630738509099368911949753588779385249732371221083478214162163727576979004958886975979146720473051002205447914845 : Int) = (76390336656687643389543380363105036311695233843286573519772074828054152528405058374523340687441416580276675422635384233277664302719836 : Int) * 1148968610053 * 1543627006966401579011060491070267701519006477969038193352288978654995428995661948003050748039881846067894092689896973023865 := rfl
  have hBridge21 : (q11EdgeS000G021082F03LogY * q11EdgeS000G021082F03LogH0) = N3.frac (76390336656687643389543380363105036311695233843286573519772074828054152528405058374523340687441416580276675422635384233277664302719836) (1773578976634458970307362630738509099368911949753588779385249732371221083478214162163727576979004958886975979146720473051002205447914845) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1773578976634458970307362630738509099368911949753588779385249732371221083478214162163727576979004958886975979146720473051002205447914845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1773578976634458970307362630738509099368911949753588779385249732371221083478214162163727576979004958886975979146720473051002205447914845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (76390336656687643389543380363105036311695233843286573519772074828054152528405058374523340687441416580276675422635384233277664302719836 : Int) * (1773578976634458970307362630738509099368911949753588779385249732371221083478214162163727576979004958886975979146720473051002205447914845 : Int) = (152780673313375286779086760726210072623390467686573147039544149656108305056810116749046681374882833160553350845270768466555328605439672 : Int) * 1 * 1773578976634458970307362630738509099368911949753588779385249732371221083478214162163727576979004958886975979146720473051002205447914845 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G021082F03LogY * q11EdgeS000G021082F03LogH0)) = N3.frac (152780673313375286779086760726210072623390467686573147039544149656108305056810116749046681374882833160553350845270768466555328605439672) (1773578976634458970307362630738509099368911949753588779385249732371221083478214162163727576979004958886975979146720473051002205447914845) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1148968610053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (5292952134033549316825215688394437124164653564642397599217681155358057475590473788591994849701072437338605716063912038635658826421112373368194641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6081435856517587315022895796236485985768764584879447355566523277253478451263272644326273290383575840872406748102953789144866556274986676082974570667733325973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (49456982277 : Int) * (214156549657559071481035592363430128325832972075883345797986907998522237569789779254816693745916584088042029911803912921645975121 : Int) * (6081435856517587315022895796236485985768764584879447355566523277253478451263272644326273290383575840872406748102953789144866556274986676082974570667733325973 : Int) = (10591536680917369417318153433124360399538556981219198532250500931160943845679476663221211489475533240362674880979189994465096281227679930517 : Int) * 1148968610053 * 5292952134033549316825215688394437124164653564642397599217681155358057475590473788591994849701072437338605716063912038635658826421112373368194641 := rfl
  have hBridge31 : (q11EdgeS000G021082F03LogY * q11EdgeS000G021082F03LogP6) = N3.frac (10591536680917369417318153433124360399538556981219198532250500931160943845679476663221211489475533240362674880979189994465096281227679930517) (6081435856517587315022895796236485985768764584879447355566523277253478451263272644326273290383575840872406748102953789144866556274986676082974570667733325973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1148968610053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1148968610053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1320128866887122772662809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (49456982277 : Int) * (49456982277 : Int) * (1320128866887122772662809 : Int) = (2445993095947492104729 : Int) * 1148968610053 * 1148968610053 := rfl
  have hBridge36 : (q11EdgeS000G021082F03LogY * q11EdgeS000G021082F03LogY) = N3.frac (2445993095947492104729) (1320128866887122772662809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G021082F03LogY ^ 2) = (q11EdgeS000G021082F03LogY * q11EdgeS000G021082F03LogY) := pow_two q11EdgeS000G021082F03LogY
  have hBridge38 : (q11EdgeS000G021082F03LogY ^ 2) = N3.frac (2445993095947492104729) (1320128866887122772662809) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1320128866887122772662809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1320128866887122772662809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1320128866887122772662809 - (2445993095947492104729 : Int) * 1) * (1320128866887122772662809 : Int) = (1317682873791175280558080 : Int) * 1 * 1320128866887122772662809 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G021082F03LogY ^ 2)) = N3.frac (1317682873791175280558080) (1320128866887122772662809) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (6081435856517587315022895796236485985768764584879447355566523277253478451263272644326273290383575840872406748102953789144866556274986676082974570667733325973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1320128866887122772662809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6070167903447547042145214995028454439943584065645803631684059625004825222529330247827789547897138301526899426268242902774254408815598884662661165520529653760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1317682873791175280558080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (10591536680917369417318153433124360399538556981219198532250500931160943845679476663221211489475533240362674880979189994465096281227679930517 : Int) * 1320128866887122772662809 * (6070167903447547042145214995028454439943584065645803631684059625004825222529330247827789547897138301526899426268242902774254408815598884662661165520529653760 : Int) = (10591536680917369417318153433124360399538556981219198532250500931160943845679476663221211489475533240362674880979189994465096281227679930517 : Int) * 6081435856517587315022895796236485985768764584879447355566523277253478451263272644326273290383575840872406748102953789144866556274986676082974570667733325973 * (1317682873791175280558080 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G021082F03LogY * q11EdgeS000G021082F03LogP6) / ((1 : Rat) - (q11EdgeS000G021082F03LogY ^ 2))) = N3.frac (10591536680917369417318153433124360399538556981219198532250500931160943845679476663221211489475533240362674880979189994465096281227679930517) (6070167903447547042145214995028454439943584065645803631684059625004825222529330247827789547897138301526899426268242902774254408815598884662661165520529653760) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6070167903447547042145214995028454439943584065645803631684059625004825222529330247827789547897138301526899426268242902774254408815598884662661165520529653760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3035083951723773521072607497514227219971792032822901815842029812502412611264665123913894773948569150763449713134121451387127204407799442331330582760264826880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (10591536680917369417318153433124360399538556981219198532250500931160943845679476663221211489475533240362674880979189994465096281227679930517 : Int) * (3035083951723773521072607497514227219971792032822901815842029812502412611264665123913894773948569150763449713134121451387127204407799442331330582760264826880 : Int) = (10591536680917369417318153433124360399538556981219198532250500931160943845679476663221211489475533240362674880979189994465096281227679930517 : Int) * 1 * 6070167903447547042145214995028454439943584065645803631684059625004825222529330247827789547897138301526899426268242902774254408815598884662661165520529653760 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G021082F03LogY * q11EdgeS000G021082F03LogP6) / ((1 : Rat) - (q11EdgeS000G021082F03LogY ^ 2)))) = N3.frac (10591536680917369417318153433124360399538556981219198532250500931160943845679476663221211489475533240362674880979189994465096281227679930517) (3035083951723773521072607497514227219971792032822901815842029812502412611264665123913894773948569150763449713134121451387127204407799442331330582760264826880) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS000G021082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G021082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G021082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G021082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1198425592331 : Int) * 549755813888 - (599212796165 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS000G021082F03LogUp - q11EdgeS000G021082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1198425592330 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (599212796165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1198425592330 : Int) = (1 : Int) * 1099511627776 * (599212796165 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G021082F03LogUp - q11EdgeS000G021082F03LogDown) / q11EdgeS000G021082F03LogDown) = N3.frac (1) (1198425592330) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1773578976634458970307362630738509099368911949753588779385249732371221083478214162163727576979004958886975979146720473051002205447914845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (3035083951723773521072607497514227219971792032822901815842029812502412611264665123913894773948569150763449713134121451387127204407799442331330582760264826880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (233701464282730561122590777308595495937827986527363439819836295562685771067379214541369897594039824608785627911327351756808794739400557059512454872540391669760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((152780673313375286779086760726210072623390467686573147039544149656108305056810116749046681374882833160553350845270768466555328605439672 : Int) * 3035083951723773521072607497514227219971792032822901815842029812502412611264665123913894773948569150763449713134121451387127204407799442331330582760264826880 - (10591536680917369417318153433124360399538556981219198532250500931160943845679476663221211489475533240362674880979189994465096281227679930517 : Int) * 1773578976634458970307362630738509099368911949753588779385249732371221083478214162163727576979004958886975979146720473051002205447914845) * (233701464282730561122590777308595495937827986527363439819836295562685771067379214541369897594039824608785627911327351756808794739400557059512454872540391669760 : Int) = (20131647667131906112734477330885434966847465192901446542194631824643513914989445686315057286383845878219644515010146341685572241336932790172945926051838565167 : Int) * 1773578976634458970307362630738509099368911949753588779385249732371221083478214162163727576979004958886975979146720473051002205447914845 * 3035083951723773521072607497514227219971792032822901815842029812502412611264665123913894773948569150763449713134121451387127204407799442331330582760264826880 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G021082F03LogY * q11EdgeS000G021082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G021082F03LogY * q11EdgeS000G021082F03LogP6) / ((1 : Rat) - (q11EdgeS000G021082F03LogY ^ 2))))) = N3.frac (20131647667131906112734477330885434966847465192901446542194631824643513914989445686315057286383845878219644515010146341685572241336932790172945926051838565167) (233701464282730561122590777308595495937827986527363439819836295562685771067379214541369897594039824608785627911327351756808794739400557059512454872540391669760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G021082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (233701464282730561122590777308595495937827986527363439819836295562685771067379214541369897594039824608785627911327351756808794739400557059512454872540391669760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (4457501683859454367114844843074712675816116076037663265606618796590533658359131136729619933968349926162445600725695643554855246341715947332619759989555200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((20131647667131906112734477330885434966847465192901446542194631824643513914989445686315057286383845878219644515010146341685572241336932790172945926051838565167 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 233701464282730561122590777308595495937827986527363439819836295562685771067379214541369897594039824608785627911327351756808794739400557059512454872540391669760) * (4457501683859454367114844843074712675816116076037663265606618796590533658359131136729619933968349926162445600725695643554855246341715947332619759989555200000000000000000000 : Int) = (15832504329083617314671312815577427714548918217821112534107665190027480266343358029088538165389638086916210514054751643454361127826997440445444703939424978427211207118428467 : Int) * 233701464282730561122590777308595495937827986527363439819836295562685771067379214541369897594039824608785627911327351756808794739400557059512454872540391669760 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G021082F03LogY * q11EdgeS000G021082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G021082F03LogY * q11EdgeS000G021082F03LogP6) / ((1 : Rat) - (q11EdgeS000G021082F03LogY ^ 2))))) + ((q11EdgeS000G021082F03LogK : Rat) * L2.lo)) = N3.frac (15832504329083617314671312815577427714548918217821112534107665190027480266343358029088538165389638086916210514054751643454361127826997440445444703939424978427211207118428467) (4457501683859454367114844843074712675816116076037663265606618796590533658359131136729619933968349926162445600725695643554855246341715947332619759989555200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1773578976634458970307362630738509099368911949753588779385249732371221083478214162163727576979004958886975979146720473051002205447914845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (3035083951723773521072607497514227219971792032822901815842029812502412611264665123913894773948569150763449713134121451387127204407799442331330582760264826880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (46740292856546112224518155461719099187565597305472687963967259112537154213475842908273979518807964921757125582265470351361758947880111411902490974508078333952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((152780673313375286779086760726210072623390467686573147039544149656108305056810116749046681374882833160553350845270768466555328605439672 : Int) * 3035083951723773521072607497514227219971792032822901815842029812502412611264665123913894773948569150763449713134121451387127204407799442331330582760264826880 + (10591536680917369417318153433124360399538556981219198532250500931160943845679476663221211489475533240362674880979189994465096281227679930517 : Int) * 1773578976634458970307362630738509099368911949753588779385249732371221083478214162163727576979004958886975979146720473051002205447914845) * (46740292856546112224518155461719099187565597305472687963967259112537154213475842908273979518807964921757125582265470351361758947880111411902490974508078333952 : Int) = (4026329533426381548766225238432065046768618778810589614226481386480017576313317817020081904204650402857242778848453071507500782426438387559554647022909572957 : Int) * 1773578976634458970307362630738509099368911949753588779385249732371221083478214162163727576979004958886975979146720473051002205447914845 * 3035083951723773521072607497514227219971792032822901815842029812502412611264665123913894773948569150763449713134121451387127204407799442331330582760264826880 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G021082F03LogY * q11EdgeS000G021082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G021082F03LogY * q11EdgeS000G021082F03LogP6) / ((1 : Rat) - (q11EdgeS000G021082F03LogY ^ 2))))) = N3.frac (4026329533426381548766225238432065046768618778810589614226481386480017576313317817020081904204650402857242778848453071507500782426438387559554647022909572957) (46740292856546112224518155461719099187565597305472687963967259112537154213475842908273979518807964921757125582265470351361758947880111411902490974508078333952) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (46740292856546112224518155461719099187565597305472687963967259112537154213475842908273979518807964921757125582265470351361758947880111411902490974508078333952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1198425592330 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (233701464282730561122590777308595495937827986527363439819836295562685771067379214541369897594039824608785627911327351756808794739400557059512454872540391669760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((4026329533426381548766225238432065046768618778810589614226481386480017576313317817020081904204650402857242778848453071507500782426438387559554647022909572957 : Int) * 1198425592330 + (1 : Int) * 46740292856546112224518155461719099187565597305472687963967259112537154213475842908273979518807964921757125582265470351361758947880111411902490974508078333952) * (233701464282730561122590777308595495937827986527363439819836295562685771067379214541369897594039824608785627911327351756808794739400557059512454872540391669760 : Int) = (20131647667326914814589990817417898547559175069338398082352765564492048370150964050479599684350669628125014502934524849141286118017829155395793517755646338257 : Int) * 46740292856546112224518155461719099187565597305472687963967259112537154213475842908273979518807964921757125582265470351361758947880111411902490974508078333952 * 1198425592330 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G021082F03LogY * q11EdgeS000G021082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G021082F03LogY * q11EdgeS000G021082F03LogP6) / ((1 : Rat) - (q11EdgeS000G021082F03LogY ^ 2))))) + ((q11EdgeS000G021082F03LogUp - q11EdgeS000G021082F03LogDown) / q11EdgeS000G021082F03LogDown)) = N3.frac (20131647667326914814589990817417898547559175069338398082352765564492048370150964050479599684350669628125014502934524849141286118017829155395793517755646338257) (233701464282730561122590777308595495937827986527363439819836295562685771067379214541369897594039824608785627911327351756808794739400557059512454872540391669760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G021082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (233701464282730561122590777308595495937827986527363439819836295562685771067379214541369897594039824608785627911327351756808794739400557059512454872540391669760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (4457501683859454367114844843074712675816116076037663265606618796590533658359131136729619933968349926162445600725695643554855246341715947332619759989555200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((20131647667326914814589990817417898547559175069338398082352765564492048370150964050479599684350669628125014502934524849141286118017829155395793517755646338257 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 233701464282730561122590777308595495937827986527363439819836295562685771067379214541369897594039824608785627911327351756808794739400557059512454872540391669760) * (4457501683859454367114844843074712675816116076037663265606618796590533658359131136729619933968349926162445600725695643554855246341715947332619759989555200000000000000000000 : Int) = (15832504329087336810502306864801253481805171722821797825776505096195184880110232339428999348046950858191010232451788722893517507836410837738666970430376717898409523203532493 : Int) * 233701464282730561122590777308595495937827986527363439819836295562685771067379214541369897594039824608785627911327351756808794739400557059512454872540391669760 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G021082F03LogY * q11EdgeS000G021082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G021082F03LogY * q11EdgeS000G021082F03LogP6) / ((1 : Rat) - (q11EdgeS000G021082F03LogY ^ 2))))) + ((q11EdgeS000G021082F03LogUp - q11EdgeS000G021082F03LogDown) / q11EdgeS000G021082F03LogDown)) + ((q11EdgeS000G021082F03LogK : Rat) * L2.hi)) = N3.frac (15832504329087336810502306864801253481805171722821797825776505096195184880110232339428999348046950858191010232451788722893517507836410837738666970430376717898409523203532493) (4457501683859454367114844843074712675816116076037663265606618796590533658359131136729619933968349926162445600725695643554855246341715947332619759989555200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (4457501683859454367114844843074712675816116076037663265606618796590533658359131136729619933968349926162445600725695643554855246341715947332619759989555200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3905331695033 : Int) * 4457501683859454367114844843074712675816116076037663265606618796590533658359131136729619933968349926162445600725695643554855246341715947332619759989555200000000000000000000 ≤ (15832504329083617314671312815577427714548918217821112534107665190027480266343358029088538165389638086916210514054751643454361127826997440445444703939424978427211207118428467 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2000231201381895484660690082252925405544178936020596853139736577199482231683054909380126914705119639090802959769158310554852528449242620156314140217357070933162158186299392 rfl
  have hInt114 : (15832504329083617314671312815577427714548918217821112534107665190027480266343358029088538165389638086916210514054751643454361127826997440445444703939424978427211207118428467 : Int) * 1099511627776 < ((3905331695033 : Int)+1) * 4457501683859454367114844843074712675816116076037663265606618796590533658359131136729619933968349926162445600725695643554855246341715947332619759989555200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2457270482477558882454154760821787270271937140017066412466882219391051426676076227349493019263230287071642640956537333000002717892473327176305619772198129066837841813700607 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G021082F03LogY * q11EdgeS000G021082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G021082F03LogY * q11EdgeS000G021082F03LogP6) / ((1 : Rat) - (q11EdgeS000G021082F03LogY ^ 2))))) + ((q11EdgeS000G021082F03LogK : Rat) * L2.lo))) = N3.frac (3905331695033) 1099511627776 := root129_rdn_cert (3905331695033 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (4457501683859454367114844843074712675816116076037663265606618796590533658359131136729619933968349926162445600725695643554855246341715947332619759989555200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3905331695035 : Int)-1) * 4457501683859454367114844843074712675816116076037663265606618796590533658359131136729619933968349926162445600725695643554855246341715947332619759989555200000000000000000000 < (15832504329087336810502306864801253481805171722821797825776505096195184880110232339428999348046950858191010232451788722893517507836410837738666970430376717898409523203532493 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1632358433164753971803983957313625328336903898290430355533119704970300523361787470734533315045382696041010028619315203365747942880533274458101021663731858976053531737325567 rfl
  have hInt118 : (15832504329087336810502306864801253481805171722821797825776505096195184880110232339428999348046950858191010232451788722893517507836410837738666970430376717898409523203532493 : Int) * 1099511627776 ≤ (3905331695035 : Int) * 4457501683859454367114844843074712675816116076037663265606618796590533658359131136729619933968349926162445600725695643554855246341715947332619759989555200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2825143250694700395310860885761087347479212177747232910073499091620233134997343665995086618922967230121435572106380440189107303461182672874518738325823341023946468262674432 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G021082F03LogY * q11EdgeS000G021082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G021082F03LogY * q11EdgeS000G021082F03LogP6) / ((1 : Rat) - (q11EdgeS000G021082F03LogY ^ 2))))) + ((q11EdgeS000G021082F03LogUp - q11EdgeS000G021082F03LogDown) / q11EdgeS000G021082F03LogDown)) + ((q11EdgeS000G021082F03LogK : Rat) * L2.hi))) = N3.frac (3905331695035) 1099511627776 := root129_rup_cert (3905331695035 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G021082F03LogPositive.lo = N3.frac (3905331695033) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G021082F03LogPositive.hi = N3.frac (3905331695035) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3905331695033 : Int) * 1099511627776 = (3905331695033 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G021082F03LogY * q11EdgeS000G021082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G021082F03LogY * q11EdgeS000G021082F03LogP6) / ((1 : Rat) - (q11EdgeS000G021082F03LogY ^ 2))))) + ((q11EdgeS000G021082F03LogK : Rat) * L2.lo))) = q11EdgeS000G021082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3905331695035 : Int) * 1099511627776 = (3905331695035 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G021082F03LogY * q11EdgeS000G021082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G021082F03LogY * q11EdgeS000G021082F03LogP6) / ((1 : Rat) - (q11EdgeS000G021082F03LogY ^ 2))))) + ((q11EdgeS000G021082F03LogUp - q11EdgeS000G021082F03LogDown) / q11EdgeS000G021082F03LogDown)) + ((q11EdgeS000G021082F03LogK : Rat) * L2.hi))) = q11EdgeS000G021082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G021082F03LogValue : QI := ⟨((3905331695033 : Rat) / 1099511627776), ((3905331695035 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G021082F03LogValue_exact : logI q11EdgeS000G021082F03LogArgument = q11EdgeS000G021082F03LogValue := by
  refine q11LogI082_exact q11EdgeS000G021082F03LogArgument q11EdgeS000G021082F03LogK q11EdgeS000G021082F03LogPositive q11EdgeS000G021082F03LogValue q11EdgeS000G021082F03LogK_exact q11EdgeS000G021082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082F03LogArgument = N3.frac (3407983440243817180835413745109016602855481) (97709378136278240986551522360162025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97709378136278240986551522360162025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97709378136278240986551522360162024999999 rfl
  have hInt7 : (0 : Int) * 97709378136278240986551522360162025000000 < (3407983440243817180835413745109016602855481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3407983440243817180835413745109016602855480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G021082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G021082F03LogPositive.lo = N3.frac (3905331695033) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G021082F03LogPositive.hi = N3.frac (3905331695035) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G021082F03LogValue.lo = N3.frac (3905331695033) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G021082F03LogValue.hi = N3.frac (3905331695035) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3905331695033 : Int) * 1099511627776 = (3905331695033 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G021082F03LogPositive.lo = q11EdgeS000G021082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3905331695035 : Int) * 1099511627776 = (3905331695035 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G021082F03LogPositive.hi = q11EdgeS000G021082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G021082F03AtanMagnitude : Rat := ((1846034711091718585941 : Rat) / 11801935787500000000)
def q11EdgeS000G021082F03AtanReduced : Rat := ((11801935787500000000 : Rat) / 1846034711091718585941)
def q11EdgeS000G021082F03AtanRatio : Rat := ((11801935787500000000 : Rat) / 1846034711091718585941)
def q11EdgeS000G021082F03AtanDown : Rat := ((7029318327 : Rat) / 1099511627776)
def q11EdgeS000G021082F03AtanUp : Rat := ((878664791 : Rat) / 137438953472)
def q11EdgeS000G021082F03AtanIndex : Nat := 0
theorem q11EdgeS000G021082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G021082F03AtanArgument = q11EdgeS000G021082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G021082F03AtanArgument = N3.frac (1846034711091718585941) (11801935787500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11801935787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11801935787499999999 rfl
  have hInt5 : (0 : Int) * 11801935787500000000 ≤ (1846034711091718585941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1846034711091718585941 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G021082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G021082F03AtanMagnitude = N3.frac (1846034711091718585941) (11801935787500000000) := rfl
  have hInt8 : (11801935787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11801935787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1846034711091718585941 : Int) * 11801935787500000000 = (1846034711091718585941 : Int) * 11801935787500000000 := rfl
  have hBridge11 : q11EdgeS000G021082F03AtanArgument = q11EdgeS000G021082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G021082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G021082F03AtanMagnitude = q11EdgeS000G021082F03AtanReduced := by
  have hBridge1 : q11EdgeS000G021082F03AtanMagnitude = N3.frac (1846034711091718585941) (11801935787500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11801935787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11801935787499999999 rfl
  have hInt5 : (1 : Int) * 11801935787500000000 < (1846034711091718585941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1834232775304218585940 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G021082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (11801935787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1846034711091718585941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1846034711091718585941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 11801935787500000000 * (1846034711091718585941 : Int) = (11801935787500000000 : Int) * 1 * (1846034711091718585941 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G021082F03AtanMagnitude) = N3.frac (11801935787500000000) (1846034711091718585941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G021082F03AtanReduced = N3.frac (11801935787500000000) (1846034711091718585941) := rfl
  have hInt14 : (1846034711091718585941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1846034711091718585941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11801935787500000000 : Int) * 1846034711091718585941 = (11801935787500000000 : Int) * 1846034711091718585941 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G021082F03AtanMagnitude) = q11EdgeS000G021082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G021082F03AtanIndex_exact : atIdx q11EdgeS000G021082F03AtanReduced = q11EdgeS000G021082F03AtanIndex := by
  have hBridge1 : q11EdgeS000G021082F03AtanReduced = N3.frac (11801935787500000000) (1846034711091718585941) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1846034711091718585941 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1846034711091718585940 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (11801935787500000000 : Int) * 8 < (1 : Int) * 1846034711091718585941 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1751619224791718585940 rfl
  have hBridge13 : q11EdgeS000G021082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G021082F03AtanIndex]
theorem q11EdgeS000G021082F03AtanRatio_exact : (q11EdgeS000G021082F03AtanReduced - (q11EdgeS000G021082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G021082F03AtanReduced * ((q11EdgeS000G021082F03AtanIndex : Rat) / 4)) = q11EdgeS000G021082F03AtanRatio := by
  have hBridge1 : q11EdgeS000G021082F03AtanReduced = N3.frac (11801935787500000000) (1846034711091718585941) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G021082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G021082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G021082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G021082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1846034711091718585941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1846034711091718585941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((11801935787500000000 : Int) * 1 - (0 : Int) * 1846034711091718585941) * (1846034711091718585941 : Int) = (11801935787500000000 : Int) * 1846034711091718585941 * 1 := rfl
  have hBridge16 : (q11EdgeS000G021082F03AtanReduced - ((q11EdgeS000G021082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (11801935787500000000) (1846034711091718585941) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1846034711091718585941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11801935787500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1846034711091718585941 * 1 := rfl
  have hBridge22 : (q11EdgeS000G021082F03AtanReduced * ((q11EdgeS000G021082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G021082F03AtanReduced * ((q11EdgeS000G021082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1846034711091718585941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1846034711091718585941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (11801935787500000000 : Int) * 1 * (1846034711091718585941 : Int) = (11801935787500000000 : Int) * 1846034711091718585941 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G021082F03AtanReduced - ((q11EdgeS000G021082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G021082F03AtanReduced * ((q11EdgeS000G021082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (11801935787500000000) (1846034711091718585941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G021082F03AtanRatio = N3.frac (11801935787500000000) (1846034711091718585941) := rfl
  have hInt35 : (1846034711091718585941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1846034711091718585941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (11801935787500000000 : Int) * 1846034711091718585941 = (11801935787500000000 : Int) * 1846034711091718585941 := rfl
  have hBridge38 : ((q11EdgeS000G021082F03AtanReduced - ((q11EdgeS000G021082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G021082F03AtanReduced * ((q11EdgeS000G021082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G021082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G021082F03AtanDown_exact : rdn q11EdgeS000G021082F03AtanRatio = q11EdgeS000G021082F03AtanDown := by
  have hBridge1 : q11EdgeS000G021082F03AtanRatio = N3.frac (11801935787500000000) (1846034711091718585941) := rfl
  have hInt2 : 0 < (1846034711091718585941 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (7029318327 : Int) * 1846034711091718585941 ≤ (11801935787500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1666785799518404159293 rfl
  have hInt4 : (11801935787500000000 : Int) * 1099511627776 < ((7029318327 : Int)+1) * 1846034711091718585941 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 179248911573314426647 rfl
  have hBridge5 : (rdn q11EdgeS000G021082F03AtanRatio) = N3.frac (7029318327) 1099511627776 := root129_rdn_cert (7029318327 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G021082F03AtanDown = N3.frac (7029318327) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7029318327 : Int) * 1099511627776 = (7029318327 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G021082F03AtanRatio) = q11EdgeS000G021082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G021082F03AtanUp_exact : rup q11EdgeS000G021082F03AtanRatio = q11EdgeS000G021082F03AtanUp := by
  have hBridge1 : q11EdgeS000G021082F03AtanRatio = N3.frac (11801935787500000000) (1846034711091718585941) := rfl
  have hInt2 : 0 < (1846034711091718585941 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((7029318328 : Int)-1) * 1846034711091718585941 < (11801935787500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1666785799518404159292 rfl
  have hInt4 : (11801935787500000000 : Int) * 1099511627776 ≤ (7029318328 : Int) * 1846034711091718585941 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 179248911573314426648 rfl
  have hBridge5 : (rup q11EdgeS000G021082F03AtanRatio) = N3.frac (7029318328) 1099511627776 := root129_rup_cert (7029318328 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G021082F03AtanUp = N3.frac (878664791) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7029318328 : Int) * 137438953472 = (878664791 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G021082F03AtanRatio) = q11EdgeS000G021082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G021082F03AtanH0 : Rat := ((994152658847832276983749306112472730319085701820615720078781040967551361076672894844110331538398499869693042341237055193517 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G021082F03AtanH1 : Rat := ((822334842601104431223944248796114290159771729543432469542800825408846407473561119559688061979276201 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G021082F03AtanH2 : Rat := ((136043252304623349683060559574547703118815109243507777111369396054471990157 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G021082F03AtanH3 : Rat := ((16076006964905651626730572874963210351476204932711 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G021082F03AtanH4 : Rat := ((13297739313915640239057575 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G021082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G021082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G021082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G021082F03AtanP1 : Rat := ((49411316142298078929 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G021082F03AtanP2 : Rat := ((2441478162914126708556264394883913787041 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G021082F03AtanP3 : Rat := ((120636649362267047990297806818404137948823143816791515359089 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G021082F03AtanP4 : Rat := ((5960815619986539037317743776110349616757758578906771553030517419229162299535681 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G021082F03AtanP5 : Rat := ((294531745065103407693303431978201716089245538973253855081004306830745091664824906404075474989765649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G021082F03AtanP6 : Rat := ((14553201169354566556580837912847987693808725931348472694502932092445182781689928432602791527021576756050921788614909921 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G021082F03AtanH6_exact : hsum (-q11EdgeS000G021082F03AtanDown ^ 2) 6 0 = q11EdgeS000G021082F03AtanH6 := by
  have hBridge1 : q11EdgeS000G021082F03AtanDown = N3.frac (7029318327) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7029318327 : Int) * (7029318327 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (49411316142298078929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G021082F03AtanDown * q11EdgeS000G021082F03AtanDown) = N3.frac (49411316142298078929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F03AtanDown ^ 2) = (q11EdgeS000G021082F03AtanDown * q11EdgeS000G021082F03AtanDown) := pow_two q11EdgeS000G021082F03AtanDown
  have hBridge8 : (q11EdgeS000G021082F03AtanDown ^ 2) = N3.frac (49411316142298078929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082F03AtanDown ^ 2)) = N3.frac (-49411316142298078929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (49411316142298078929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G021082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G021082F03AtanH5_exact : hsum (-q11EdgeS000G021082F03AtanDown ^ 2) 5 1 = q11EdgeS000G021082F03AtanH5 := by
  have hBridge1 : q11EdgeS000G021082F03AtanDown = N3.frac (7029318327) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7029318327 : Int) * (7029318327 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (49411316142298078929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G021082F03AtanDown * q11EdgeS000G021082F03AtanDown) = N3.frac (49411316142298078929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F03AtanDown ^ 2) = (q11EdgeS000G021082F03AtanDown * q11EdgeS000G021082F03AtanDown) := pow_two q11EdgeS000G021082F03AtanDown
  have hBridge8 : (q11EdgeS000G021082F03AtanDown ^ 2) = N3.frac (49411316142298078929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082F03AtanDown ^ 2)) = N3.frac (-49411316142298078929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (49411316142298078929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-49411316142298078929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G021082F03AtanDown ^ 2)) * q11EdgeS000G021082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G021082F03AtanDown ^ 2)) * q11EdgeS000G021082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G021082F03AtanDown ^ 2)) * q11EdgeS000G021082F03AtanH6)) = q11EdgeS000G021082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082F03AtanDown ^ 2) 5 0 q11EdgeS000G021082F03AtanH6 q11EdgeS000G021082F03AtanH5 q11EdgeS000G021082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ee37deaf50214b5c : q11EdgeS000G021082F03AtanH4 = N3.frac (13297739313915640239057575) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G021082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082F03AtanH4_exact : hsum (-q11EdgeS000G021082F03AtanDown ^ 2) 4 2 = q11EdgeS000G021082F03AtanH4 := by
  have hBridge1 : q11EdgeS000G021082F03AtanDown = N3.frac (7029318327) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7029318327 : Int) * (7029318327 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (49411316142298078929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G021082F03AtanDown * q11EdgeS000G021082F03AtanDown) = N3.frac (49411316142298078929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F03AtanDown ^ 2) = (q11EdgeS000G021082F03AtanDown * q11EdgeS000G021082F03AtanDown) := pow_two q11EdgeS000G021082F03AtanDown
  have hBridge8 : (q11EdgeS000G021082F03AtanDown ^ 2) = N3.frac (49411316142298078929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082F03AtanDown ^ 2)) = N3.frac (-49411316142298078929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (49411316142298078929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082F03AtanH4 = N3.frac (13297739313915640239057575) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ee37deaf50214b5c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-49411316142298078929 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-49411316142298078929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G021082F03AtanDown ^ 2)) * q11EdgeS000G021082F03AtanH5) = N3.frac (-49411316142298078929) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-49411316142298078929 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297739313915640239057575 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G021082F03AtanDown ^ 2)) * q11EdgeS000G021082F03AtanH5)) = N3.frac (13297739313915640239057575) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297739313915640239057575 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297739313915640239057575 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G021082F03AtanDown ^ 2)) * q11EdgeS000G021082F03AtanH5)) = q11EdgeS000G021082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082F03AtanDown ^ 2) 4 1 q11EdgeS000G021082F03AtanH5 q11EdgeS000G021082F03AtanH4 q11EdgeS000G021082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1f5be4f3599a3146 : q11EdgeS000G021082F03AtanH3 = N3.frac (16076006964905651626730572874963210351476204932711) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G021082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082F03AtanH3_exact : hsum (-q11EdgeS000G021082F03AtanDown ^ 2) 3 3 = q11EdgeS000G021082F03AtanH3 := by
  have hBridge1 : q11EdgeS000G021082F03AtanDown = N3.frac (7029318327) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7029318327 : Int) * (7029318327 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (49411316142298078929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G021082F03AtanDown * q11EdgeS000G021082F03AtanDown) = N3.frac (49411316142298078929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F03AtanDown ^ 2) = (q11EdgeS000G021082F03AtanDown * q11EdgeS000G021082F03AtanDown) := pow_two q11EdgeS000G021082F03AtanDown
  have hBridge8 : (q11EdgeS000G021082F03AtanDown ^ 2) = N3.frac (49411316142298078929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082F03AtanDown ^ 2)) = N3.frac (-49411316142298078929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (49411316142298078929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082F03AtanH3 = N3.frac (16076006964905651626730572874963210351476204932711) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1f5be4f3599a3146
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082F03AtanH4 = N3.frac (13297739313915640239057575) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ee37deaf50214b5c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-49411316142298078929 : Int) * (13297739313915640239057575 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-73006533468639072851469273700409248436148575 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G021082F03AtanDown ^ 2)) * q11EdgeS000G021082F03AtanH4) = N3.frac (-73006533468639072851469273700409248436148575) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-73006533468639072851469273700409248436148575 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16076006964905651626730572874963210351476204932711 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G021082F03AtanDown ^ 2)) * q11EdgeS000G021082F03AtanH4)) = N3.frac (16076006964905651626730572874963210351476204932711) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16076006964905651626730572874963210351476204932711 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16076006964905651626730572874963210351476204932711 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G021082F03AtanDown ^ 2)) * q11EdgeS000G021082F03AtanH4)) = q11EdgeS000G021082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082F03AtanDown ^ 2) 3 2 q11EdgeS000G021082F03AtanH4 q11EdgeS000G021082F03AtanH3 q11EdgeS000G021082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1b6400f0b59b5ead : q11EdgeS000G021082F03AtanH2 = N3.frac (136043252304623349683060559574547703118815109243507777111369396054471990157) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G021082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082F03AtanH2_exact : hsum (-q11EdgeS000G021082F03AtanDown ^ 2) 2 4 = q11EdgeS000G021082F03AtanH2 := by
  have hBridge1 : q11EdgeS000G021082F03AtanDown = N3.frac (7029318327) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7029318327 : Int) * (7029318327 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (49411316142298078929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G021082F03AtanDown * q11EdgeS000G021082F03AtanDown) = N3.frac (49411316142298078929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F03AtanDown ^ 2) = (q11EdgeS000G021082F03AtanDown * q11EdgeS000G021082F03AtanDown) := pow_two q11EdgeS000G021082F03AtanDown
  have hBridge8 : (q11EdgeS000G021082F03AtanDown ^ 2) = N3.frac (49411316142298078929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082F03AtanDown ^ 2)) = N3.frac (-49411316142298078929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (49411316142298078929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082F03AtanH2 = N3.frac (136043252304623349683060559574547703118815109243507777111369396054471990157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1b6400f0b59b5ead
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082F03AtanH3 = N3.frac (16076006964905651626730572874963210351476204932711) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1f5be4f3599a3146
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-49411316142298078929 : Int) * (16076006964905651626730572874963210351476204932711 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-794336662448738970669596531404519980230163182976532798856289011946519 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G021082F03AtanDown ^ 2)) * q11EdgeS000G021082F03AtanH3) = N3.frac (-794336662448738970669596531404519980230163182976532798856289011946519) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-794336662448738970669596531404519980230163182976532798856289011946519 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136043252304623349683060559574547703118815109243507777111369396054471990157 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G021082F03AtanDown ^ 2)) * q11EdgeS000G021082F03AtanH3)) = N3.frac (136043252304623349683060559574547703118815109243507777111369396054471990157) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136043252304623349683060559574547703118815109243507777111369396054471990157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136043252304623349683060559574547703118815109243507777111369396054471990157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G021082F03AtanDown ^ 2)) * q11EdgeS000G021082F03AtanH3)) = q11EdgeS000G021082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082F03AtanDown ^ 2) 2 3 q11EdgeS000G021082F03AtanH3 q11EdgeS000G021082F03AtanH2 q11EdgeS000G021082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fde3c98a389ea8cc : q11EdgeS000G021082F03AtanH1 = N3.frac (822334842601104431223944248796114290159771729543432469542800825408846407473561119559688061979276201) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G021082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082F03AtanH1_exact : hsum (-q11EdgeS000G021082F03AtanDown ^ 2) 1 5 = q11EdgeS000G021082F03AtanH1 := by
  have hBridge1 : q11EdgeS000G021082F03AtanDown = N3.frac (7029318327) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7029318327 : Int) * (7029318327 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (49411316142298078929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G021082F03AtanDown * q11EdgeS000G021082F03AtanDown) = N3.frac (49411316142298078929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F03AtanDown ^ 2) = (q11EdgeS000G021082F03AtanDown * q11EdgeS000G021082F03AtanDown) := pow_two q11EdgeS000G021082F03AtanDown
  have hBridge8 : (q11EdgeS000G021082F03AtanDown ^ 2) = N3.frac (49411316142298078929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082F03AtanDown ^ 2)) = N3.frac (-49411316142298078929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (49411316142298078929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082F03AtanH1 = N3.frac (822334842601104431223944248796114290159771729543432469542800825408846407473561119559688061979276201) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fde3c98a389ea8cc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082F03AtanH2 = N3.frac (136043252304623349683060559574547703118815109243507777111369396054471990157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1b6400f0b59b5ead
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-49411316142298078929 : Int) * (136043252304623349683060559574547703118815109243507777111369396054471990157 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-6722076148650166046369359721091320756503854626282295603397867569395650661830733050780497101853 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G021082F03AtanDown ^ 2)) * q11EdgeS000G021082F03AtanH2) = N3.frac (-6722076148650166046369359721091320756503854626282295603397867569395650661830733050780497101853) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-6722076148650166046369359721091320756503854626282295603397867569395650661830733050780497101853 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822334842601104431223944248796114290159771729543432469542800825408846407473561119559688061979276201 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G021082F03AtanDown ^ 2)) * q11EdgeS000G021082F03AtanH2)) = N3.frac (822334842601104431223944248796114290159771729543432469542800825408846407473561119559688061979276201) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822334842601104431223944248796114290159771729543432469542800825408846407473561119559688061979276201 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822334842601104431223944248796114290159771729543432469542800825408846407473561119559688061979276201 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G021082F03AtanDown ^ 2)) * q11EdgeS000G021082F03AtanH2)) = q11EdgeS000G021082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082F03AtanDown ^ 2) 1 4 q11EdgeS000G021082F03AtanH2 q11EdgeS000G021082F03AtanH1 q11EdgeS000G021082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_311b88178be46ef2 : q11EdgeS000G021082F03AtanH0 = N3.frac (994152658847832276983749306112472730319085701820615720078781040967551361076672894844110331538398499869693042341237055193517) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G021082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082F03AtanH0_exact : hsum (-q11EdgeS000G021082F03AtanDown ^ 2) 0 6 = q11EdgeS000G021082F03AtanH0 := by
  have hBridge1 : q11EdgeS000G021082F03AtanDown = N3.frac (7029318327) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7029318327 : Int) * (7029318327 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (49411316142298078929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G021082F03AtanDown * q11EdgeS000G021082F03AtanDown) = N3.frac (49411316142298078929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F03AtanDown ^ 2) = (q11EdgeS000G021082F03AtanDown * q11EdgeS000G021082F03AtanDown) := pow_two q11EdgeS000G021082F03AtanDown
  have hBridge8 : (q11EdgeS000G021082F03AtanDown ^ 2) = N3.frac (49411316142298078929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082F03AtanDown ^ 2)) = N3.frac (-49411316142298078929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (49411316142298078929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082F03AtanH0 = N3.frac (994152658847832276983749306112472730319085701820615720078781040967551361076672894844110331538398499869693042341237055193517) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_311b88178be46ef2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082F03AtanH1 = N3.frac (822334842601104431223944248796114290159771729543432469542800825408846407473561119559688061979276201) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fde3c98a389ea8cc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-49411316142298078929 : Int) * (822334842601104431223944248796114290159771729543432469542800825408846407473561119559688061979276201 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-13544215627530033779575108686841297851028418635332361022811300597973399810965088303129474454565233129678868270729756243 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G021082F03AtanDown ^ 2)) * q11EdgeS000G021082F03AtanH1) = N3.frac (-13544215627530033779575108686841297851028418635332361022811300597973399810965088303129474454565233129678868270729756243) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-13544215627530033779575108686841297851028418635332361022811300597973399810965088303129474454565233129678868270729756243 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994152658847832276983749306112472730319085701820615720078781040967551361076672894844110331538398499869693042341237055193517 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G021082F03AtanDown ^ 2)) * q11EdgeS000G021082F03AtanH1)) = N3.frac (994152658847832276983749306112472730319085701820615720078781040967551361076672894844110331538398499869693042341237055193517) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994152658847832276983749306112472730319085701820615720078781040967551361076672894844110331538398499869693042341237055193517 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994152658847832276983749306112472730319085701820615720078781040967551361076672894844110331538398499869693042341237055193517 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G021082F03AtanDown ^ 2)) * q11EdgeS000G021082F03AtanH1)) = q11EdgeS000G021082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082F03AtanDown ^ 2) 0 5 q11EdgeS000G021082F03AtanH1 q11EdgeS000G021082F03AtanH0 q11EdgeS000G021082F03AtanH1_exact hBridge33
theorem q11EdgeS000G021082F03AtanP0_exact : (q11EdgeS000G021082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G021082F03AtanP0 := by
  have hBridge1 : q11EdgeS000G021082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G021082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f1184a7ac771297f : q11EdgeS000G021082F03AtanP1 = N3.frac (49411316142298078929) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G021082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082F03AtanP1_exact : (q11EdgeS000G021082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G021082F03AtanP1 := by
  have hBridge1 : q11EdgeS000G021082F03AtanP1 = N3.frac (49411316142298078929) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f1184a7ac771297f
  have hBridge2 : q11EdgeS000G021082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G021082F03AtanDown = N3.frac (7029318327) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7029318327 : Int) * (7029318327 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (49411316142298078929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G021082F03AtanDown * q11EdgeS000G021082F03AtanDown) = N3.frac (49411316142298078929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082F03AtanDown ^ 2) = (q11EdgeS000G021082F03AtanDown * q11EdgeS000G021082F03AtanDown) := pow_two q11EdgeS000G021082F03AtanDown
  have hBridge10 : (q11EdgeS000G021082F03AtanDown ^ 2) = N3.frac (49411316142298078929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (49411316142298078929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (49411316142298078929 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082F03AtanP0 * (q11EdgeS000G021082F03AtanDown ^ 2)) = N3.frac (49411316142298078929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (49411316142298078929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (49411316142298078929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082F03AtanP0 * (q11EdgeS000G021082F03AtanDown ^ 2)) = q11EdgeS000G021082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082F03AtanDown ^ 2) 0 q11EdgeS000G021082F03AtanP0 q11EdgeS000G021082F03AtanP1 q11EdgeS000G021082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e8d6d5cdd8be12c7 : q11EdgeS000G021082F03AtanP2 = N3.frac (2441478162914126708556264394883913787041) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G021082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082F03AtanP2_exact : (q11EdgeS000G021082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G021082F03AtanP2 := by
  have hBridge1 : q11EdgeS000G021082F03AtanP2 = N3.frac (2441478162914126708556264394883913787041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e8d6d5cdd8be12c7
  have hBridge2 : q11EdgeS000G021082F03AtanP1 = N3.frac (49411316142298078929) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f1184a7ac771297f
  have hBridge3 : q11EdgeS000G021082F03AtanDown = N3.frac (7029318327) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7029318327 : Int) * (7029318327 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (49411316142298078929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G021082F03AtanDown * q11EdgeS000G021082F03AtanDown) = N3.frac (49411316142298078929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082F03AtanDown ^ 2) = (q11EdgeS000G021082F03AtanDown * q11EdgeS000G021082F03AtanDown) := pow_two q11EdgeS000G021082F03AtanDown
  have hBridge10 : (q11EdgeS000G021082F03AtanDown ^ 2) = N3.frac (49411316142298078929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (49411316142298078929 : Int) * (49411316142298078929 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2441478162914126708556264394883913787041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082F03AtanP1 * (q11EdgeS000G021082F03AtanDown ^ 2)) = N3.frac (2441478162914126708556264394883913787041) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2441478162914126708556264394883913787041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2441478162914126708556264394883913787041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082F03AtanP1 * (q11EdgeS000G021082F03AtanDown ^ 2)) = q11EdgeS000G021082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082F03AtanDown ^ 2) 1 q11EdgeS000G021082F03AtanP1 q11EdgeS000G021082F03AtanP2 q11EdgeS000G021082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_713d9ff197b50ab6 : q11EdgeS000G021082F03AtanP3 = N3.frac (120636649362267047990297806818404137948823143816791515359089) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G021082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082F03AtanP3_exact : (q11EdgeS000G021082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G021082F03AtanP3 := by
  have hBridge1 : q11EdgeS000G021082F03AtanP3 = N3.frac (120636649362267047990297806818404137948823143816791515359089) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_713d9ff197b50ab6
  have hBridge2 : q11EdgeS000G021082F03AtanP2 = N3.frac (2441478162914126708556264394883913787041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e8d6d5cdd8be12c7
  have hBridge3 : q11EdgeS000G021082F03AtanDown = N3.frac (7029318327) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7029318327 : Int) * (7029318327 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (49411316142298078929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G021082F03AtanDown * q11EdgeS000G021082F03AtanDown) = N3.frac (49411316142298078929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082F03AtanDown ^ 2) = (q11EdgeS000G021082F03AtanDown * q11EdgeS000G021082F03AtanDown) := pow_two q11EdgeS000G021082F03AtanDown
  have hBridge10 : (q11EdgeS000G021082F03AtanDown ^ 2) = N3.frac (49411316142298078929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2441478162914126708556264394883913787041 : Int) * (49411316142298078929 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (120636649362267047990297806818404137948823143816791515359089 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082F03AtanP2 * (q11EdgeS000G021082F03AtanDown ^ 2)) = N3.frac (120636649362267047990297806818404137948823143816791515359089) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (120636649362267047990297806818404137948823143816791515359089 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (120636649362267047990297806818404137948823143816791515359089 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082F03AtanP2 * (q11EdgeS000G021082F03AtanDown ^ 2)) = q11EdgeS000G021082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082F03AtanDown ^ 2) 2 q11EdgeS000G021082F03AtanP2 q11EdgeS000G021082F03AtanP3 q11EdgeS000G021082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_28ca283e388c765c : q11EdgeS000G021082F03AtanP4 = N3.frac (5960815619986539037317743776110349616757758578906771553030517419229162299535681) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G021082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082F03AtanP4_exact : (q11EdgeS000G021082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G021082F03AtanP4 := by
  have hBridge1 : q11EdgeS000G021082F03AtanP4 = N3.frac (5960815619986539037317743776110349616757758578906771553030517419229162299535681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_28ca283e388c765c
  have hBridge2 : q11EdgeS000G021082F03AtanP3 = N3.frac (120636649362267047990297806818404137948823143816791515359089) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_713d9ff197b50ab6
  have hBridge3 : q11EdgeS000G021082F03AtanDown = N3.frac (7029318327) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7029318327 : Int) * (7029318327 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (49411316142298078929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G021082F03AtanDown * q11EdgeS000G021082F03AtanDown) = N3.frac (49411316142298078929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082F03AtanDown ^ 2) = (q11EdgeS000G021082F03AtanDown * q11EdgeS000G021082F03AtanDown) := pow_two q11EdgeS000G021082F03AtanDown
  have hBridge10 : (q11EdgeS000G021082F03AtanDown ^ 2) = N3.frac (49411316142298078929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (120636649362267047990297806818404137948823143816791515359089 : Int) * (49411316142298078929 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (5960815619986539037317743776110349616757758578906771553030517419229162299535681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082F03AtanP3 * (q11EdgeS000G021082F03AtanDown ^ 2)) = N3.frac (5960815619986539037317743776110349616757758578906771553030517419229162299535681) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5960815619986539037317743776110349616757758578906771553030517419229162299535681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (5960815619986539037317743776110349616757758578906771553030517419229162299535681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082F03AtanP3 * (q11EdgeS000G021082F03AtanDown ^ 2)) = q11EdgeS000G021082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082F03AtanDown ^ 2) 3 q11EdgeS000G021082F03AtanP3 q11EdgeS000G021082F03AtanP4 q11EdgeS000G021082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_232044f68675d799 : q11EdgeS000G021082F03AtanP5 = N3.frac (294531745065103407693303431978201716089245538973253855081004306830745091664824906404075474989765649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G021082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082F03AtanP5_exact : (q11EdgeS000G021082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G021082F03AtanP5 := by
  have hBridge1 : q11EdgeS000G021082F03AtanP5 = N3.frac (294531745065103407693303431978201716089245538973253855081004306830745091664824906404075474989765649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_232044f68675d799
  have hBridge2 : q11EdgeS000G021082F03AtanP4 = N3.frac (5960815619986539037317743776110349616757758578906771553030517419229162299535681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_28ca283e388c765c
  have hBridge3 : q11EdgeS000G021082F03AtanDown = N3.frac (7029318327) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7029318327 : Int) * (7029318327 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (49411316142298078929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G021082F03AtanDown * q11EdgeS000G021082F03AtanDown) = N3.frac (49411316142298078929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082F03AtanDown ^ 2) = (q11EdgeS000G021082F03AtanDown * q11EdgeS000G021082F03AtanDown) := pow_two q11EdgeS000G021082F03AtanDown
  have hBridge10 : (q11EdgeS000G021082F03AtanDown ^ 2) = N3.frac (49411316142298078929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5960815619986539037317743776110349616757758578906771553030517419229162299535681 : Int) * (49411316142298078929 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (294531745065103407693303431978201716089245538973253855081004306830745091664824906404075474989765649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082F03AtanP4 * (q11EdgeS000G021082F03AtanDown ^ 2)) = N3.frac (294531745065103407693303431978201716089245538973253855081004306830745091664824906404075474989765649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (294531745065103407693303431978201716089245538973253855081004306830745091664824906404075474989765649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (294531745065103407693303431978201716089245538973253855081004306830745091664824906404075474989765649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082F03AtanP4 * (q11EdgeS000G021082F03AtanDown ^ 2)) = q11EdgeS000G021082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082F03AtanDown ^ 2) 4 q11EdgeS000G021082F03AtanP4 q11EdgeS000G021082F03AtanP5 q11EdgeS000G021082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1534663c59271974 : q11EdgeS000G021082F03AtanP6 = N3.frac (14553201169354566556580837912847987693808725931348472694502932092445182781689928432602791527021576756050921788614909921) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G021082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082F03AtanP6_exact : (q11EdgeS000G021082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G021082F03AtanP6 := by
  have hBridge1 : q11EdgeS000G021082F03AtanP6 = N3.frac (14553201169354566556580837912847987693808725931348472694502932092445182781689928432602791527021576756050921788614909921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1534663c59271974
  have hBridge2 : q11EdgeS000G021082F03AtanP5 = N3.frac (294531745065103407693303431978201716089245538973253855081004306830745091664824906404075474989765649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_232044f68675d799
  have hBridge3 : q11EdgeS000G021082F03AtanDown = N3.frac (7029318327) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7029318327 : Int) * (7029318327 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (49411316142298078929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G021082F03AtanDown * q11EdgeS000G021082F03AtanDown) = N3.frac (49411316142298078929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082F03AtanDown ^ 2) = (q11EdgeS000G021082F03AtanDown * q11EdgeS000G021082F03AtanDown) := pow_two q11EdgeS000G021082F03AtanDown
  have hBridge10 : (q11EdgeS000G021082F03AtanDown ^ 2) = N3.frac (49411316142298078929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (294531745065103407693303431978201716089245538973253855081004306830745091664824906404075474989765649 : Int) * (49411316142298078929 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (14553201169354566556580837912847987693808725931348472694502932092445182781689928432602791527021576756050921788614909921 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082F03AtanP5 * (q11EdgeS000G021082F03AtanDown ^ 2)) = N3.frac (14553201169354566556580837912847987693808725931348472694502932092445182781689928432602791527021576756050921788614909921) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14553201169354566556580837912847987693808725931348472694502932092445182781689928432602791527021576756050921788614909921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (14553201169354566556580837912847987693808725931348472694502932092445182781689928432602791527021576756050921788614909921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082F03AtanP5 * (q11EdgeS000G021082F03AtanDown ^ 2)) = q11EdgeS000G021082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082F03AtanDown ^ 2) 5 q11EdgeS000G021082F03AtanP5 q11EdgeS000G021082F03AtanP6 q11EdgeS000G021082F03AtanP5_exact hBridge19
def q11EdgeS000G021082F03AtanSeries : QI := ⟨((109827044036225071572831734503572721983765154279021565276975786422909655229797308380369753324574381421965818519158117758912611985026051846240019736646751670697 : Rat) / (5005 * 2 ^ 520)), ((109827044051849423067163275700407910565001603441425823107319034302053044861468225393057650442025777276850943386025205379210127748742152523459750419522089070167 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G021082F03AtanShifted : QI := ⟨((109827044036225071572831734503572721983765154279021565276975786422909655229797308380369753324574381421965818519158117758912611985026051846240019736646751670697 : Rat) / (5005 * 2 ^ 520)), ((109827044051849423067163275700407910565001603441425823107319034302053044861468225393057650442025777276850943386025205379210127748742152523459750419522089070167 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G021082F03AtanPositive : QI := ⟨((512602392675940821924906595098754478727229128926684074011212499620675372329098517465209318898890471562773975593780986393462528543600211766613546359352075015323396114626031173 : Rat) / (95462799072265625 * 2 ^ 520)), ((512602392676238832781157879162460293902093849898953326606378268378918675600711049910082117936818376973675401000630724280643828437170196296364546183069607972499124579305607611 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G021082F03AtanValue : QI := ⟨((53752487613 : Rat) / 34359738368), ((860039801809 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_e764d95640d56ef9 : q11EdgeS000G021082F03AtanSeries.lo = N3.frac (109827044036225071572831734503572721983765154279021565276975786422909655229797308380369753324574381421965818519158117758912611985026051846240019736646751670697) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G021082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cee7ceaa67fe62d6 : q11EdgeS000G021082F03AtanSeries.hi = N3.frac (109827044051849423067163275700407910565001603441425823107319034302053044861468225393057650442025777276850943386025205379210127748742152523459750419522089070167) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G021082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082F03AtanSeries_exact : atser q11EdgeS000G021082F03AtanRatio = q11EdgeS000G021082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G021082F03AtanRatio q11EdgeS000G021082F03AtanDown q11EdgeS000G021082F03AtanUp q11EdgeS000G021082F03AtanH0 q11EdgeS000G021082F03AtanP6 q11EdgeS000G021082F03AtanSeries
    q11EdgeS000G021082F03AtanDown_exact q11EdgeS000G021082F03AtanUp_exact q11EdgeS000G021082F03AtanH0_exact q11EdgeS000G021082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082F03AtanDown = N3.frac (7029318327) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G021082F03AtanUp = N3.frac (878664791) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G021082F03AtanH0 = N3.frac (994152658847832276983749306112472730319085701820615720078781040967551361076672894844110331538398499869693042341237055193517) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_311b88178be46ef2
  have hBridge7 : q11EdgeS000G021082F03AtanP6 = N3.frac (14553201169354566556580837912847987693808725931348472694502932092445182781689928432602791527021576756050921788614909921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1534663c59271974
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (7029318327 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7029318327 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G021082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (7029318327 : Int) * (994152658847832276983749306112472730319085701820615720078781040967551361076672894844110331538398499869693042341237055193517 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (6988215504674846128824009278629937686519677681691311347574077455093346594730051231911848561492910679363340414393644619923299579686059 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G021082F03AtanDown * q11EdgeS000G021082F03AtanH0) = N3.frac (6988215504674846128824009278629937686519677681691311347574077455093346594730051231911848561492910679363340414393644619923299579686059) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (7029318327 : Int) * (14553201169354566556580837912847987693808725931348472694502932092445182781689928432602791527021576756050921788614909921 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (102299083696261885457314966397798788661160141621747962934928532712661381570197853962613186792253085215745952673954406253139422167 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G021082F03AtanDown * q11EdgeS000G021082F03AtanP6) = N3.frac (102299083696261885457314966397798788661160141621747962934928532712661381570197853962613186792253085215745952673954406253139422167) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (102299083696261885457314966397798788661160141621747962934928532712661381570197853962613186792253085215745952673954406253139422167 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (102299083696261885457314966397798788661160141621747962934928532712661381570197853962613186792253085215745952673954406253139422167 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G021082F03AtanDown * q11EdgeS000G021082F03AtanP6) / (13 : Rat)) = N3.frac (102299083696261885457314966397798788661160141621747962934928532712661381570197853962613186792253085215745952673954406253139422167) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((6988215504674846128824009278629937686519677681691311347574077455093346594730051231911848561492910679363340414393644619923299579686059 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (102299083696261885457314966397798788661160141621747962934928532712661381570197853962613186792253085215745952673954406253139422167 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (109827044036225071572831734503572721983765154279021565276975786422909655229797308380369753324574381421965818519158117758912611985026051846240019736646751670697 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G021082F03AtanDown * q11EdgeS000G021082F03AtanH0) - ((q11EdgeS000G021082F03AtanDown * q11EdgeS000G021082F03AtanP6) / (13 : Rat))) = N3.frac (109827044036225071572831734503572721983765154279021565276975786422909655229797308380369753324574381421965818519158117758912611985026051846240019736646751670697) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((6988215504674846128824009278629937686519677681691311347574077455093346594730051231911848561492910679363340414393644619923299579686059 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (102299083696261885457314966397798788661160141621747962934928532712661381570197853962613186792253085215745952673954406253139422167 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (109827044036225071572831734582343016429886806081154089403280853692002964278543239840264723513323645231018166070370271588947487601150435405184912551564106739287 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G021082F03AtanDown * q11EdgeS000G021082F03AtanH0) + ((q11EdgeS000G021082F03AtanDown * q11EdgeS000G021082F03AtanP6) / (13 : Rat))) = N3.frac (109827044036225071572831734582343016429886806081154089403280853692002964278543239840264723513323645231018166070370271588947487601150435405184912551564106739287) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((878664791 : Int) * 1099511627776 - (7029318327 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G021082F03AtanUp - q11EdgeS000G021082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((109827044036225071572831734582343016429886806081154089403280853692002964278543239840264723513323645231018166070370271588947487601150435405184912551564106739287 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (109827044051849423067163275700407910565001603441425823107319034302053044861468225393057650442025777276850943386025205379210127748742152523459750419522089070167 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G021082F03AtanDown * q11EdgeS000G021082F03AtanH0) + ((q11EdgeS000G021082F03AtanDown * q11EdgeS000G021082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G021082F03AtanUp - q11EdgeS000G021082F03AtanDown)) = N3.frac (109827044051849423067163275700407910565001603441425823107319034302053044861468225393057650442025777276850943386025205379210127748742152523459750419522089070167) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G021082F03AtanSeries.lo = N3.frac (109827044036225071572831734503572721983765154279021565276975786422909655229797308380369753324574381421965818519158117758912611985026051846240019736646751670697) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e764d95640d56ef9
  have hBridge52 : q11EdgeS000G021082F03AtanSeries.hi = N3.frac (109827044051849423067163275700407910565001603441425823107319034302053044861468225393057650442025777276850943386025205379210127748742152523459750419522089070167) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cee7ceaa67fe62d6
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (109827044036225071572831734503572721983765154279021565276975786422909655229797308380369753324574381421965818519158117758912611985026051846240019736646751670697 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (109827044036225071572831734503572721983765154279021565276975786422909655229797308380369753324574381421965818519158117758912611985026051846240019736646751670697 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G021082F03AtanDown * q11EdgeS000G021082F03AtanH0) - ((q11EdgeS000G021082F03AtanDown * q11EdgeS000G021082F03AtanP6) / (13 : Rat))) = q11EdgeS000G021082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (109827044051849423067163275700407910565001603441425823107319034302053044861468225393057650442025777276850943386025205379210127748742152523459750419522089070167 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (109827044051849423067163275700407910565001603441425823107319034302053044861468225393057650442025777276850943386025205379210127748742152523459750419522089070167 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G021082F03AtanDown * q11EdgeS000G021082F03AtanH0) + ((q11EdgeS000G021082F03AtanDown * q11EdgeS000G021082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G021082F03AtanUp - q11EdgeS000G021082F03AtanDown)) = q11EdgeS000G021082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_86b92dc66b5ca6a0 : q11EdgeS000G021082F03AtanShifted.lo = N3.frac (109827044036225071572831734503572721983765154279021565276975786422909655229797308380369753324574381421965818519158117758912611985026051846240019736646751670697) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G021082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fb5b1764d31a4cbc : q11EdgeS000G021082F03AtanShifted.hi = N3.frac (109827044051849423067163275700407910565001603441425823107319034302053044861468225393057650442025777276850943386025205379210127748742152523459750419522089070167) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G021082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082F03AtanShifted_exact : atanS q11EdgeS000G021082F03AtanReduced = q11EdgeS000G021082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G021082F03AtanReduced q11EdgeS000G021082F03AtanRatio q11EdgeS000G021082F03AtanIndex q11EdgeS000G021082F03AtanSeries q11EdgeS000G021082F03AtanShifted
    q11EdgeS000G021082F03AtanIndex_exact q11EdgeS000G021082F03AtanRatio_exact q11EdgeS000G021082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082F03AtanSeries.lo = N3.frac (109827044036225071572831734503572721983765154279021565276975786422909655229797308380369753324574381421965818519158117758912611985026051846240019736646751670697) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e764d95640d56ef9
  have hBridge5 : q11EdgeS000G021082F03AtanSeries.hi = N3.frac (109827044051849423067163275700407910565001603441425823107319034302053044861468225393057650442025777276850943386025205379210127748742152523459750419522089070167) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cee7ceaa67fe62d6
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (109827044036225071572831734503572721983765154279021565276975786422909655229797308380369753324574381421965818519158117758912611985026051846240019736646751670697 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (109827044036225071572831734503572721983765154279021565276975786422909655229797308380369753324574381421965818519158117758912611985026051846240019736646751670697 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G021082F03AtanSeries.lo) = N3.frac (109827044036225071572831734503572721983765154279021565276975786422909655229797308380369753324574381421965818519158117758912611985026051846240019736646751670697) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (109827044051849423067163275700407910565001603441425823107319034302053044861468225393057650442025777276850943386025205379210127748742152523459750419522089070167 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (109827044051849423067163275700407910565001603441425823107319034302053044861468225393057650442025777276850943386025205379210127748742152523459750419522089070167 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G021082F03AtanSeries.hi) = N3.frac (109827044051849423067163275700407910565001603441425823107319034302053044861468225393057650442025777276850943386025205379210127748742152523459750419522089070167) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G021082F03AtanShifted.lo = N3.frac (109827044036225071572831734503572721983765154279021565276975786422909655229797308380369753324574381421965818519158117758912611985026051846240019736646751670697) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_86b92dc66b5ca6a0
  have hBridge17 : q11EdgeS000G021082F03AtanShifted.hi = N3.frac (109827044051849423067163275700407910565001603441425823107319034302053044861468225393057650442025777276850943386025205379210127748742152523459750419522089070167) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fb5b1764d31a4cbc
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (109827044036225071572831734503572721983765154279021565276975786422909655229797308380369753324574381421965818519158117758912611985026051846240019736646751670697 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (109827044036225071572831734503572721983765154279021565276975786422909655229797308380369753324574381421965818519158117758912611985026051846240019736646751670697 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G021082F03AtanSeries.lo) = q11EdgeS000G021082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (109827044051849423067163275700407910565001603441425823107319034302053044861468225393057650442025777276850943386025205379210127748742152523459750419522089070167 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (109827044051849423067163275700407910565001603441425823107319034302053044861468225393057650442025777276850943386025205379210127748742152523459750419522089070167 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G021082F03AtanSeries.hi) = q11EdgeS000G021082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G021082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_155fd80ce33636af : q11EdgeS000G021082F03AtanPositive.lo = N3.frac (512602392675940821924906595098754478727229128926684074011212499620675372329098517465209318898890471562773975593780986393462528543600211766613546359352075015323396114626031173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G021082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_463bc5a87457b62a : q11EdgeS000G021082F03AtanPositive.hi = N3.frac (512602392676238832781157879162460293902093849898953326606378268378918675600711049910082117936818376973675401000630724280643828437170196296364546183069607972499124579305607611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G021082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082F03AtanPositive_exact : atanP q11EdgeS000G021082F03AtanMagnitude = q11EdgeS000G021082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G021082F03AtanMagnitude q11EdgeS000G021082F03AtanReduced q11EdgeS000G021082F03AtanShifted q11EdgeS000G021082F03AtanPositive
    q11EdgeS000G021082F03AtanReduced_exact q11EdgeS000G021082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082F03AtanMagnitude = N3.frac (1846034711091718585941) (11801935787500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11801935787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11801935787499999999 rfl
  have hInt7 : (1 : Int) * 11801935787500000000 < (1846034711091718585941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1834232775304218585940 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G021082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G021082F03AtanShifted.lo = N3.frac (109827044036225071572831734503572721983765154279021565276975786422909655229797308380369753324574381421965818519158117758912611985026051846240019736646751670697) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_86b92dc66b5ca6a0
  have hBridge24 : q11EdgeS000G021082F03AtanShifted.hi = N3.frac (109827044051849423067163275700407910565001603441425823107319034302053044861468225393057650442025777276850943386025205379210127748742152523459750419522089070167) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fb5b1764d31a4cbc
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (109827044051849423067163275700407910565001603441425823107319034302053044861468225393057650442025777276850943386025205379210127748742152523459750419522089070167 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (512602392675940821924906595098754478727229128926684074011212499620675372329098517465209318898890471562773975593780986393462528543600211766613546359352075015323396114626031173 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G021082F03AtanShifted.hi) = N3.frac (512602392675940821924906595098754478727229128926684074011212499620675372329098517465209318898890471562773975593780986393462528543600211766613546359352075015323396114626031173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (109827044036225071572831734503572721983765154279021565276975786422909655229797308380369753324574381421965818519158117758912611985026051846240019736646751670697 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (512602392676238832781157879162460293902093849898953326606378268378918675600711049910082117936818376973675401000630724280643828437170196296364546183069607972499124579305607611 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G021082F03AtanShifted.lo) = N3.frac (512602392676238832781157879162460293902093849898953326606378268378918675600711049910082117936818376973675401000630724280643828437170196296364546183069607972499124579305607611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G021082F03AtanPositive.lo = N3.frac (512602392675940821924906595098754478727229128926684074011212499620675372329098517465209318898890471562773975593780986393462528543600211766613546359352075015323396114626031173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_155fd80ce33636af
  have hBridge46 : q11EdgeS000G021082F03AtanPositive.hi = N3.frac (512602392676238832781157879162460293902093849898953326606378268378918675600711049910082117936818376973675401000630724280643828437170196296364546183069607972499124579305607611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_463bc5a87457b62a
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (512602392675940821924906595098754478727229128926684074011212499620675372329098517465209318898890471562773975593780986393462528543600211766613546359352075015323396114626031173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (512602392675940821924906595098754478727229128926684074011212499620675372329098517465209318898890471562773975593780986393462528543600211766613546359352075015323396114626031173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G021082F03AtanShifted.hi) = q11EdgeS000G021082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (512602392676238832781157879162460293902093849898953326606378268378918675600711049910082117936818376973675401000630724280643828437170196296364546183069607972499124579305607611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (512602392676238832781157879162460293902093849898953326606378268378918675600711049910082117936818376973675401000630724280643828437170196296364546183069607972499124579305607611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G021082F03AtanShifted.lo) = q11EdgeS000G021082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G021082F03AtanValue_exact : atanI q11EdgeS000G021082F03AtanArgument = q11EdgeS000G021082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G021082F03AtanArgument q11EdgeS000G021082F03AtanMagnitude q11EdgeS000G021082F03AtanPositive q11EdgeS000G021082F03AtanValue
    q11EdgeS000G021082F03AtanMagnitude_exact q11EdgeS000G021082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082F03AtanArgument = N3.frac (1846034711091718585941) (11801935787500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11801935787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11801935787499999999 rfl
  have hInt7 : (0 : Int) * 11801935787500000000 ≤ (1846034711091718585941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1846034711091718585941 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G021082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G021082F03AtanPositive.lo = N3.frac (512602392675940821924906595098754478727229128926684074011212499620675372329098517465209318898890471562773975593780986393462528543600211766613546359352075015323396114626031173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_155fd80ce33636af
  have hBridge10 : q11EdgeS000G021082F03AtanPositive.hi = N3.frac (512602392676238832781157879162460293902093849898953326606378268378918675600711049910082117936818376973675401000630724280643828437170196296364546183069607972499124579305607611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_463bc5a87457b62a
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1720079603616 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (512602392675940821924906595098754478727229128926684074011212499620675372329098517465209318898890471562773975593780986393462528543600211766613546359352075015323396114626031173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 31701541355768139644980935928760478837932131704860314194361046946408494101708269546666841619388143428709307066292868475191254174306230798823752493847443448901416527748661248 rfl
  have hInt13 : (512602392675940821924906595098754478727229128926684074011212499620675372329098517465209318898890471562773975593780986393462528543600211766613546359352075015323396114626031173 : Int) * 1099511627776 < ((1720079603616 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 295964858494635661543339352723682196298953737104050471232916419000014498918399653397148494622434862702094450014875894632831393205936897045814433117849094151098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G021082F03AtanPositive.lo) = N3.frac (1720079603616) 1099511627776 := root129_rdn_cert (1720079603616 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1720079603618 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (512602392676238832781157879162460293902093849898953326606378268378918675600711049910082117936818376973675401000630724280643828437170196296364546183069607972499124579305607611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 31701543157133224632009572988829240516857540361576284697584179421907301905304602060289545851949521861903914558774195773917852875722819093339280257363009727319828135344603135 rfl
  have hInt17 : (512602392676238832781157879162460293902093849898953326606378268378918675600711049910082117936818376973675401000630724280643828437170196296364546183069607972499124579305607611 : Int) * 1099511627776 ≤ (1720079603618 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 295964856693270576556310715663613434620028328447334500729693286524515691114803320883525790389873484268899842522394567334104794504520308751298905354333527872680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G021082F03AtanPositive.hi) = N3.frac (1720079603618) 1099511627776 := root129_rup_cert (1720079603618 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G021082F03AtanValue.lo = N3.frac (53752487613) (34359738368) := rfl
  have hBridge20 : q11EdgeS000G021082F03AtanValue.hi = N3.frac (860039801809) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1720079603616 : Int) * 34359738368 = (53752487613 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G021082F03AtanPositive.lo) = q11EdgeS000G021082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1720079603618 : Int) * 549755813888 = (860039801809 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G021082F03AtanPositive.hi) = q11EdgeS000G021082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G021082F03 : EV := ⟨⟨((5103420208787 : Rat) / 1099511627776), ((2551710104397 : Rat) / 549755813888)⟩, ⟨((3905331695033 : Rat) / 2199023255552), ((3905331695035 : Rat) / 2199023255552)⟩, ⟨((53752487613 : Rat) / 34359738368), ((860039801809 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G021082F03AtU_exact : edge q11EdgeS000G021082F03U q11EdgeS000G021082Y = q11EdgeS000G021082F03 := by
  refine q11Edge082_exact q11EdgeS000G021082F03U q11EdgeS000G021082Y q11EdgeS000G021082F03LogArgument q11EdgeS000G021082F03AtanArgument q11EdgeS000G021082F03LogValue q11EdgeS000G021082F03AtanValue q11EdgeS000G021082F03
    q11EdgeS000G021082F03LogArgument_exact q11EdgeS000G021082F03AtanArgument_exact q11EdgeS000G021082F03LogValue_exact q11EdgeS000G021082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082F03U = N3.frac (1846034711091718585941) (312584993459824045000) := rfl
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
  have hInt18 : (0 : Int) * 312584993459824045000 ≤ (1846034711091718585941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1846034711091718585941 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G021082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62516998691964809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62516998691964808 rfl
  have hInt22 : (0 : Int) * 62516998691964809 ≤ (2360387157500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2360387157500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G021082F03LogValue.lo = N3.frac (3905331695033) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G021082F03LogValue.hi = N3.frac (3905331695035) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3905331695033 : Int) * (2199023255552 : Int) = (3905331695033 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082F03LogValue.lo) = N3.frac (3905331695033) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3905331695035 : Int) * (2199023255552 : Int) = (3905331695035 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082F03LogValue.hi) = N3.frac (3905331695035) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G021082F03AtanValue.lo = N3.frac (53752487613) (34359738368) := rfl
  have hBridge37 : q11EdgeS000G021082F03AtanValue.hi = N3.frac (860039801809) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3905331695033 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1706308439481 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082F03LogValue.lo) - (1 : Rat)) = N3.frac (1706308439481) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (687381669954722899552989347840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1846034711091718585941 : Int) * (1706308439481 : Int) * (687381669954722899552989347840000 : Int) = (3149904607110669022239391695936621 : Int) * 312584993459824045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G021082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082F03LogValue.lo) - (1 : Rat))) = N3.frac (3149904607110669022239391695936621) (687381669954722899552989347840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62516998691964809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (67127116206515908159471616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2360387157500000 : Int) * (53752487613 : Int) * (67127116206515908159471616 : Int) = (3964896295168844688984375 : Int) * 62516998691964809 * 34359738368 := rfl
  have hBridge52 : (q11EdgeS000G021082Y * q11EdgeS000G021082F03AtanValue.lo) = N3.frac (3964896295168844688984375) (67127116206515908159471616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (687381669954722899552989347840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (67127116206515908159471616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (687381669954722899552989347840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((3149904607110669022239391695936621 : Int) * 67127116206515908159471616 + (3964896295168844688984375 : Int) * 687381669954722899552989347840000) * (687381669954722899552989347840000 : Int) = (3190505145173197991854591695936621 : Int) * 687381669954722899552989347840000 * 67127116206515908159471616 := rfl
  have hBridge57 : ((q11EdgeS000G021082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082F03AtanValue.lo)) = N3.frac (3190505145173197991854591695936621) (687381669954722899552989347840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3905331695035 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1706308439483 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082F03LogValue.hi) - (1 : Rat)) = N3.frac (1706308439483) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (687381669954722899552989347840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1846034711091718585941 : Int) * (1706308439483 : Int) * (687381669954722899552989347840000 : Int) = (3149904607114361091661575133108503 : Int) * 312584993459824045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G021082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082F03LogValue.hi) - (1 : Rat))) = N3.frac (3149904607114361091661575133108503) (687381669954722899552989347840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62516998691964809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1074033859304254530551545856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2360387157500000 : Int) * (860039801809 : Int) * (1074033859304254530551545856 : Int) = (63438340722775277122421875 : Int) * 62516998691964809 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G021082Y * q11EdgeS000G021082F03AtanValue.hi) = N3.frac (63438340722775277122421875) (1074033859304254530551545856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (687381669954722899552989347840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1074033859304254530551545856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (687381669954722899552989347840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3149904607114361091661575133108503 : Int) * 1074033859304254530551545856 + (63438340722775277122421875 : Int) * 687381669954722899552989347840000) * (687381669954722899552989347840000 : Int) = (3190505145176937269019925133108503 : Int) * 687381669954722899552989347840000 * 1074033859304254530551545856 := rfl
  have hBridge77 : ((q11EdgeS000G021082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082F03AtanValue.hi)) = N3.frac (3190505145176937269019925133108503) (687381669954722899552989347840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (687381669954722899552989347840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5103420208787 : Int) * 687381669954722899552989347840000 ≤ (3190505145173197991854591695936621 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 397448598129578175526833169104896 rfl
  have hInt80 : (3190505145173197991854591695936621 : Int) * 1099511627776 < ((5103420208787 : Int)+1) * 687381669954722899552989347840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 289933071825144724026156178735103 rfl
  have hBridge81 : (rdn ((q11EdgeS000G021082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082F03AtanValue.lo))) = N3.frac (5103420208787) 1099511627776 := root129_rdn_cert (5103420208787 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (687381669954722899552989347840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5103420208794 : Int)-1) * 687381669954722899552989347840000 < (3190505145176937269019925133108503 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384537301162635360865900799459327 rfl
  have hInt84 : (3190505145176937269019925133108503 : Int) * 1099511627776 ≤ (5103420208794 : Int) * 687381669954722899552989347840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 302844368792087538687088548380672 rfl
  have hBridge85 : (rup ((q11EdgeS000G021082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082F03AtanValue.hi))) = N3.frac (5103420208794) 1099511627776 := root129_rup_cert (5103420208794 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G021082F03.g.lo = N3.frac (5103420208787) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5103420208787 : Int) * 1099511627776 = (5103420208787 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G021082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082F03AtanValue.lo))) = q11EdgeS000G021082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G021082F03.g.hi = N3.frac (2551710104397) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5103420208794 : Int) * 549755813888 = (2551710104397 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G021082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082F03AtanValue.hi))) = q11EdgeS000G021082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G021082F03.l.lo = N3.frac (3905331695033) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3905331695033 : Int) * 2199023255552 = (3905331695033 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082F03LogValue.lo) = q11EdgeS000G021082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G021082F03.l.hi = N3.frac (3905331695035) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3905331695035 : Int) * 2199023255552 = (3905331695035 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082F03LogValue.hi) = q11EdgeS000G021082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G021082F03.a.lo = N3.frac (53752487613) (34359738368) := rfl
  have hInt107 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (53752487613 : Int) * 34359738368 = (53752487613 : Int) * 34359738368 := rfl
  have hBridge110 : q11EdgeS000G021082F03AtanValue.lo = q11EdgeS000G021082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G021082F03.a.hi = N3.frac (860039801809) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (860039801809 : Int) * 549755813888 = (860039801809 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G021082F03AtanValue.hi = q11EdgeS000G021082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G021082F03_exact : edge (q11EdgeS000G021082X + frequencyEdge 3) q11EdgeS000G021082Y = q11EdgeS000G021082F03 := by
  rw [q11EdgeS000G021082F03U_exact]
  exact q11EdgeS000G021082F03AtU_exact

end Li2Lean.P0.Q11Data
end
