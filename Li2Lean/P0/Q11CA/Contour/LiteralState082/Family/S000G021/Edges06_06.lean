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
def q11EdgeS000G021082P06U : Rat := ((439402240522510383441 : Rat) / 312584993459824045000)
def q11EdgeS000G021082P06LogArgument : Rat := ((193213614664534339332641966483660847000481 : Rat) / 97709378136278240986551522360162025000000)
def q11EdgeS000G021082P06AtanArgument : Rat := ((439402240522510383441 : Rat) / 11801935787500000000)
theorem q11EdgeS000G021082P06U_exact : q11EdgeS000G021082X - pinnedEdge 6 = q11EdgeS000G021082P06U := by
  have hBridge1 : q11EdgeS000G021082X = N3.frac (751987233982334428441) (312584993459824045000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751987233982334428441 : Int) * 32 - (32 : Int) * 312584993459824045000) * (312584993459824045000 : Int) = (439402240522510383441 : Int) * 312584993459824045000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G021082X - pinnedEdge 6) = N3.frac (439402240522510383441) (312584993459824045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G021082P06U = N3.frac (439402240522510383441) (312584993459824045000) := rfl
  have hInt9 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (439402240522510383441 : Int) * 312584993459824045000 = (439402240522510383441 : Int) * 312584993459824045000 := rfl
  have hBridge12 : (q11EdgeS000G021082X - pinnedEdge 6) = q11EdgeS000G021082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G021082P06LogArgument_exact : q11EdgeS000G021082P06U ^ 2 + q11EdgeS000G021082Y ^ 2 = q11EdgeS000G021082P06LogArgument := by
  have hBridge1 : q11EdgeS000G021082P06U = N3.frac (439402240522510383441) (312584993459824045000) := rfl
  have hInt2 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97709378136278240986551522360162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (439402240522510383441 : Int) * (439402240522510383441 : Int) * (97709378136278240986551522360162025000000 : Int) = (193074328976202066087485716483660847000481 : Int) * 312584993459824045000 * 312584993459824045000 := rfl
  have hBridge6 : (q11EdgeS000G021082P06U * q11EdgeS000G021082P06U) = N3.frac (193074328976202066087485716483660847000481) (97709378136278240986551522360162025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P06U ^ 2) = (q11EdgeS000G021082P06U * q11EdgeS000G021082P06U) := pow_two q11EdgeS000G021082P06U
  have hBridge8 : (q11EdgeS000G021082P06U ^ 2) = N3.frac (193074328976202066087485716483660847000481) (97709378136278240986551522360162025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((193074328976202066087485716483660847000481 : Int) * 3908375125451129639462060894406481 + (5571427533290929806250000000000 : Int) * 97709378136278240986551522360162025000000) * (97709378136278240986551522360162025000000 : Int) = (193213614664534339332641966483660847000481 : Int) * 97709378136278240986551522360162025000000 * 3908375125451129639462060894406481 := rfl
  have hBridge21 : ((q11EdgeS000G021082P06U ^ 2) + (q11EdgeS000G021082Y ^ 2)) = N3.frac (193213614664534339332641966483660847000481) (97709378136278240986551522360162025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G021082P06LogArgument = N3.frac (193213614664534339332641966483660847000481) (97709378136278240986551522360162025000000) := rfl
  have hInt23 : (97709378136278240986551522360162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97709378136278240986551522360162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (193213614664534339332641966483660847000481 : Int) * 97709378136278240986551522360162025000000 = (193213614664534339332641966483660847000481 : Int) * 97709378136278240986551522360162025000000 := rfl
  have hBridge26 : ((q11EdgeS000G021082P06U ^ 2) + (q11EdgeS000G021082Y ^ 2)) = q11EdgeS000G021082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G021082P06AtanArgument_exact : q11EdgeS000G021082P06U / q11EdgeS000G021082Y = q11EdgeS000G021082P06AtanArgument := by
  have hBridge1 : q11EdgeS000G021082P06U = N3.frac (439402240522510383441) (312584993459824045000) := rfl
  have hBridge2 : q11EdgeS000G021082Y = N3.frac (2360387157500000) (62516998691964809) := rfl
  have hInt3 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62516998691964809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11801935787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2360387157500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (439402240522510383441 : Int) * 62516998691964809 * (11801935787500000000 : Int) = (439402240522510383441 : Int) * 312584993459824045000 * (2360387157500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G021082P06U / q11EdgeS000G021082Y) = N3.frac (439402240522510383441) (11801935787500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G021082P06AtanArgument = N3.frac (439402240522510383441) (11801935787500000000) := rfl
  have hInt10 : (11801935787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (11801935787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (439402240522510383441 : Int) * 11801935787500000000 = (439402240522510383441 : Int) * 11801935787500000000 := rfl
  have hBridge13 : (q11EdgeS000G021082P06U / q11EdgeS000G021082Y) = q11EdgeS000G021082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G021082P06LogK : Int := 1
def q11EdgeS000G021082P06LogDown : Rat := ((543552266989 : Rat) / 549755813888)
def q11EdgeS000G021082P06LogUp : Rat := ((1087104533979 : Rat) / 1099511627776)
def q11EdgeS000G021082P06LogY : Rat := ((-6203546899 : Rat) / 1093308080877)
theorem q11EdgeS000G021082P06LogK_exact : logRed q11EdgeS000G021082P06LogArgument = q11EdgeS000G021082P06LogK := by
  have hBridge1 : q11EdgeS000G021082P06LogArgument = N3.frac (193213614664534339332641966483660847000481) (97709378136278240986551522360162025000000) := rfl
  have hInt2 : (97709378136278240986551522360162025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-4504859509972597780919903084504406002079 : Int) * 193213614664534339332641966483660847000481 + (8908051674054612073249059906476158732168 : Int) * 97709378136278240986551522360162025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G021082P06LogArgument.num = (193213614664534339332641966483660847000481 : Int) ∧ q11EdgeS000G021082P06LogArgument.den = (97709378136278240986551522360162025000000 : Nat) := N3.canonical hInt2 (-4504859509972597780919903084504406002079) (8908051674054612073249059906476158732168) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 193213614664534339332641966483660847000481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (193213614664534339332641966483660847000481 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 193213614664534339332641966483660847000481 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97709378136278240986551522360162025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97709378136278240986551522360162025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97709378136278240986551522360162025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (97709378136278240986551522360162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (195418756272556481973103044720324050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (193213614664534339332641966483660847000481 : Int) * 1 * (195418756272556481973103044720324050000000 : Int) = (193213614664534339332641966483660847000481 : Int) * 97709378136278240986551522360162025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G021082P06LogArgument / pow2z (1 : Int)) = N3.frac (193213614664534339332641966483660847000481) (195418756272556481973103044720324050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (195418756272556481973103044720324050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195418756272556481973103044720324049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (193213614664534339332641966483660847000481 : Int) * 3 ≤ (4 : Int) * 195418756272556481973103044720324050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 202034181096622909894486279430313658998557 rfl
  have hBridge42 : (q11EdgeS000G021082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (195418756272556481973103044720324050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195418756272556481973103044720324049999999 rfl
  have hInt45 : (2 : Int) * 195418756272556481973103044720324050000000 ≤ (193213614664534339332641966483660847000481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 188803331448490054051719810010334441001443 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G021082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G021082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G021082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 193213614664534339332641966483660847000481 : Int) - (Nat.log2 97709378136278240986551522360162025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G021082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G021082P06LogDown_exact : rdn (q11EdgeS000G021082P06LogArgument / pow2z q11EdgeS000G021082P06LogK) = q11EdgeS000G021082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G021082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G021082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G021082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P06LogArgument = N3.frac (193213614664534339332641966483660847000481) (97709378136278240986551522360162025000000) := rfl
  have hInt10 : (97709378136278240986551522360162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (195418756272556481973103044720324050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (193213614664534339332641966483660847000481 : Int) * 1 * (195418756272556481973103044720324050000000 : Int) = (193213614664534339332641966483660847000481 : Int) * 97709378136278240986551522360162025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082P06LogArgument / pow2z q11EdgeS000G021082P06LogK) = N3.frac (193213614664534339332641966483660847000481) (195418756272556481973103044720324050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (195418756272556481973103044720324050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1087104533978 : Int) * 195418756272556481973103044720324050000000 ≤ (193213614664534339332641966483660847000481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49096930628566737798803072622180464960256 rfl
  have hInt18 : (193213614664534339332641966483660847000481 : Int) * 1099511627776 < ((1087104533978 : Int)+1) * 195418756272556481973103044720324050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146321825643989744174299972098143585039743 rfl
  have hBridge19 : (rdn (q11EdgeS000G021082P06LogArgument / pow2z q11EdgeS000G021082P06LogK)) = N3.frac (1087104533978) 1099511627776 := root129_rdn_cert (1087104533978 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G021082P06LogDown = N3.frac (543552266989) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1087104533978 : Int) * 549755813888 = (543552266989 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G021082P06LogArgument / pow2z q11EdgeS000G021082P06LogK)) = q11EdgeS000G021082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G021082P06LogUp_exact : rup (q11EdgeS000G021082P06LogArgument / pow2z q11EdgeS000G021082P06LogK) = q11EdgeS000G021082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G021082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G021082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G021082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P06LogArgument = N3.frac (193213614664534339332641966483660847000481) (97709378136278240986551522360162025000000) := rfl
  have hInt10 : (97709378136278240986551522360162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (195418756272556481973103044720324050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (193213614664534339332641966483660847000481 : Int) * 1 * (195418756272556481973103044720324050000000 : Int) = (193213614664534339332641966483660847000481 : Int) * 97709378136278240986551522360162025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082P06LogArgument / pow2z q11EdgeS000G021082P06LogK) = N3.frac (193213614664534339332641966483660847000481) (195418756272556481973103044720324050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (195418756272556481973103044720324050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1087104533979 : Int)-1) * 195418756272556481973103044720324050000000 < (193213614664534339332641966483660847000481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49096930628566737798803072622180464960255 rfl
  have hInt18 : (193213614664534339332641966483660847000481 : Int) * 1099511627776 ≤ (1087104533979 : Int) * 195418756272556481973103044720324050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 146321825643989744174299972098143585039744 rfl
  have hBridge19 : (rup (q11EdgeS000G021082P06LogArgument / pow2z q11EdgeS000G021082P06LogK)) = N3.frac (1087104533979) 1099511627776 := root129_rup_cert (1087104533979 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G021082P06LogUp = N3.frac (1087104533979) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1087104533979 : Int) * 1099511627776 = (1087104533979 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G021082P06LogArgument / pow2z q11EdgeS000G021082P06LogK)) = q11EdgeS000G021082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G021082P06LogY_exact : logCoordinate q11EdgeS000G021082P06LogDown = q11EdgeS000G021082P06LogY := by
  have hBridge1 : q11EdgeS000G021082P06LogDown = N3.frac (543552266989) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((543552266989 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-6203546899 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G021082P06LogDown - (1 : Rat)) = N3.frac (-6203546899) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((543552266989 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1093308080877 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G021082P06LogDown + (1 : Rat)) = N3.frac (1093308080877) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1093308080877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1093308080877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-6203546899 : Int) * 549755813888 * (1093308080877 : Int) = (-6203546899 : Int) * 549755813888 * (1093308080877 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G021082P06LogDown - (1 : Rat)) / (q11EdgeS000G021082P06LogDown + (1 : Rat))) = N3.frac (-6203546899) (1093308080877) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G021082P06LogDown = ((q11EdgeS000G021082P06LogDown - (1 : Rat)) / (q11EdgeS000G021082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G021082P06LogDown = N3.frac (-6203546899) (1093308080877) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G021082P06LogY = N3.frac (-6203546899) (1093308080877) := rfl
  have hInt23 : (1093308080877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1093308080877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-6203546899 : Int) * 1093308080877 = (-6203546899 : Int) * 1093308080877 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G021082P06LogDown = q11EdgeS000G021082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G021082P06LogH0 : Rat := ((85407947667998576349787627120560555762384149560638522519804103802987734355162147107793161090731360459284079954957114515908 : Rat) / 85407031076587229626166099395671560887296679401788337438563816173575142329746938761222529430721177388639777201450603382715)
def q11EdgeS000G021082P06LogH1 : Rat := ((23817470928196377974460858599856553169290670221799176281538505628615352288268334841994983867826593 : Rat) / 71451032512295457920491047217688240284772132814181317447541886565471052543849922421199806827240835)
def q11EdgeS000G021082P06LogH2 : Rat := ((11955379761967350755241695899795670434934366504699208195540161187938902048 : Rat) / 59775524130970678332874849948919850145568657486324686437008587897295279115)
def q11EdgeS000G021082P06LogH3 : Rat := ((1428831801085798753531021653115920532291129500245 : Rat) / 10001572152277542865273449264754118847697645850487)
def q11EdgeS000G021082P06LogH4 : Rat := ((132817116290581710470972 : Rat) / 1195322559710948773089129)
def q11EdgeS000G021082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G021082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G021082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G021082P06LogP1 : Rat := ((38483994128092516201 : Rat) / 1195322559710948773089129)
def q11EdgeS000G021082P06LogP2 : Rat := ((1481017804051059266256066294703447472401 : Rat) / 1428796021753934695039064180679159835385377978641)
def q11EdgeS000G021082P06LogP3 : Rat := ((56995480474701437555622610243086048776026635443077592868601 : Rat) / 1707872118027733666653567141397710004159104499609276755343102511351293689)
def q11EdgeS000G021082P06LogP4 : Rat := ((2193413735916221780771428259590841083784724633311853446389621050215355656704801 : Rat) / 2041458071779870226299744206219664008136346651833751927072625330442030072681426354891423052206881)
def q11EdgeS000G021082P06LogP5 : Rat := ((84411321333477348017221534545697615342873885235936806648559870025761665133454700450630716366981001 : Rat) / 2440200887902492275033317125590616025351333697193952498244680462102146923707055393177786555163462211103993634327160096649)
def q11EdgeS000G021082P06LogP6 : Rat := ((3248484794542072805686929556689884395470319510330619965926388259755051431019210269885652829454615677503743732051697201 : Rat) / 2916827171536537036015836528334276112349344954617240021183407550841780800764139699909980863459650375864527097395066723067363004712113413931228721)
theorem q11EdgeS000G021082P06LogH6_exact : hsum (q11EdgeS000G021082P06LogY ^ 2) 6 0 = q11EdgeS000G021082P06LogH6 := by
  have hBridge1 : q11EdgeS000G021082P06LogY = N3.frac (-6203546899) (1093308080877) := rfl
  have hInt2 : (1093308080877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1093308080877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1195322559710948773089129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6203546899 : Int) * (-6203546899 : Int) * (1195322559710948773089129 : Int) = (38483994128092516201 : Int) * 1093308080877 * 1093308080877 := rfl
  have hBridge6 : (q11EdgeS000G021082P06LogY * q11EdgeS000G021082P06LogY) = N3.frac (38483994128092516201) (1195322559710948773089129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P06LogY ^ 2) = (q11EdgeS000G021082P06LogY * q11EdgeS000G021082P06LogY) := pow_two q11EdgeS000G021082P06LogY
  have hBridge8 : (q11EdgeS000G021082P06LogY ^ 2) = N3.frac (38483994128092516201) (1195322559710948773089129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G021082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G021082P06LogH5_exact : hsum (q11EdgeS000G021082P06LogY ^ 2) 5 1 = q11EdgeS000G021082P06LogH5 := by
  have hBridge1 : q11EdgeS000G021082P06LogY = N3.frac (-6203546899) (1093308080877) := rfl
  have hInt2 : (1093308080877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1093308080877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1195322559710948773089129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6203546899 : Int) * (-6203546899 : Int) * (1195322559710948773089129 : Int) = (38483994128092516201 : Int) * 1093308080877 * 1093308080877 := rfl
  have hBridge6 : (q11EdgeS000G021082P06LogY * q11EdgeS000G021082P06LogY) = N3.frac (38483994128092516201) (1195322559710948773089129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P06LogY ^ 2) = (q11EdgeS000G021082P06LogY * q11EdgeS000G021082P06LogY) := pow_two q11EdgeS000G021082P06LogY
  have hBridge8 : (q11EdgeS000G021082P06LogY ^ 2) = N3.frac (38483994128092516201) (1195322559710948773089129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1195322559710948773089129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38483994128092516201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1195322559710948773089129 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G021082P06LogY ^ 2) * q11EdgeS000G021082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G021082P06LogY ^ 2) * q11EdgeS000G021082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G021082P06LogY ^ 2) * q11EdgeS000G021082P06LogH6)) = q11EdgeS000G021082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082P06LogY ^ 2) 5 0 q11EdgeS000G021082P06LogH6 q11EdgeS000G021082P06LogH5 q11EdgeS000G021082P06LogH6_exact hBridge32
theorem q11EdgeS000G021082P06LogH4_exact : hsum (q11EdgeS000G021082P06LogY ^ 2) 4 2 = q11EdgeS000G021082P06LogH4 := by
  have hBridge1 : q11EdgeS000G021082P06LogY = N3.frac (-6203546899) (1093308080877) := rfl
  have hInt2 : (1093308080877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1093308080877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1195322559710948773089129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6203546899 : Int) * (-6203546899 : Int) * (1195322559710948773089129 : Int) = (38483994128092516201 : Int) * 1093308080877 * 1093308080877 := rfl
  have hBridge6 : (q11EdgeS000G021082P06LogY * q11EdgeS000G021082P06LogY) = N3.frac (38483994128092516201) (1195322559710948773089129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P06LogY ^ 2) = (q11EdgeS000G021082P06LogY * q11EdgeS000G021082P06LogY) := pow_two q11EdgeS000G021082P06LogY
  have hBridge8 : (q11EdgeS000G021082P06LogY ^ 2) = N3.frac (38483994128092516201) (1195322559710948773089129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P06LogH4 = N3.frac (132817116290581710470972) (1195322559710948773089129) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1195322559710948773089129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1195322559710948773089129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38483994128092516201 : Int) * (1 : Int) * (1195322559710948773089129 : Int) = (3498544920735683291 : Int) * 1195322559710948773089129 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G021082P06LogY ^ 2) * q11EdgeS000G021082P06LogH5) = N3.frac (3498544920735683291) (1195322559710948773089129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1195322559710948773089129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1195322559710948773089129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1195322559710948773089129 + (3498544920735683291 : Int) * 9) * (1195322559710948773089129 : Int) = (132817116290581710470972 : Int) * 9 * 1195322559710948773089129 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G021082P06LogY ^ 2) * q11EdgeS000G021082P06LogH5)) = N3.frac (132817116290581710470972) (1195322559710948773089129) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1195322559710948773089129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1195322559710948773089129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (132817116290581710470972 : Int) * 1195322559710948773089129 = (132817116290581710470972 : Int) * 1195322559710948773089129 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G021082P06LogY ^ 2) * q11EdgeS000G021082P06LogH5)) = q11EdgeS000G021082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082P06LogY ^ 2) 4 1 q11EdgeS000G021082P06LogH5 q11EdgeS000G021082P06LogH4 q11EdgeS000G021082P06LogH5_exact hBridge32
theorem q11EdgeS000G021082P06LogH3_exact : hsum (q11EdgeS000G021082P06LogY ^ 2) 3 3 = q11EdgeS000G021082P06LogH3 := by
  have hBridge1 : q11EdgeS000G021082P06LogY = N3.frac (-6203546899) (1093308080877) := rfl
  have hInt2 : (1093308080877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1093308080877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1195322559710948773089129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6203546899 : Int) * (-6203546899 : Int) * (1195322559710948773089129 : Int) = (38483994128092516201 : Int) * 1093308080877 * 1093308080877 := rfl
  have hBridge6 : (q11EdgeS000G021082P06LogY * q11EdgeS000G021082P06LogY) = N3.frac (38483994128092516201) (1195322559710948773089129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P06LogY ^ 2) = (q11EdgeS000G021082P06LogY * q11EdgeS000G021082P06LogY) := pow_two q11EdgeS000G021082P06LogY
  have hBridge8 : (q11EdgeS000G021082P06LogY ^ 2) = N3.frac (38483994128092516201) (1195322559710948773089129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P06LogH3 = N3.frac (1428831801085798753531021653115920532291129500245) (10001572152277542865273449264754118847697645850487) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082P06LogH4 = N3.frac (132817116290581710470972) (1195322559710948773089129) := rfl
  have hInt19 : (1195322559710948773089129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1195322559710948773089129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1428796021753934695039064180679159835385377978641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38483994128092516201 : Int) * (132817116290581710470972 : Int) * (1428796021753934695039064180679159835385377978641 : Int) = (5111333123436927422496062394385272250217372 : Int) * 1195322559710948773089129 * 1195322559710948773089129 := rfl
  have hBridge23 : ((q11EdgeS000G021082P06LogY ^ 2) * q11EdgeS000G021082P06LogH4) = N3.frac (5111333123436927422496062394385272250217372) (1428796021753934695039064180679159835385377978641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1428796021753934695039064180679159835385377978641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10001572152277542865273449264754118847697645850487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1428796021753934695039064180679159835385377978641 + (5111333123436927422496062394385272250217372 : Int) * 7) * (10001572152277542865273449264754118847697645850487 : Int) = (1428831801085798753531021653115920532291129500245 : Int) * 7 * 1428796021753934695039064180679159835385377978641 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G021082P06LogY ^ 2) * q11EdgeS000G021082P06LogH4)) = N3.frac (1428831801085798753531021653115920532291129500245) (10001572152277542865273449264754118847697645850487) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10001572152277542865273449264754118847697645850487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10001572152277542865273449264754118847697645850487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1428831801085798753531021653115920532291129500245 : Int) * 10001572152277542865273449264754118847697645850487 = (1428831801085798753531021653115920532291129500245 : Int) * 10001572152277542865273449264754118847697645850487 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G021082P06LogY ^ 2) * q11EdgeS000G021082P06LogH4)) = q11EdgeS000G021082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082P06LogY ^ 2) 3 2 q11EdgeS000G021082P06LogH4 q11EdgeS000G021082P06LogH3 q11EdgeS000G021082P06LogH4_exact hBridge32
theorem q11EdgeS000G021082P06LogH2_exact : hsum (q11EdgeS000G021082P06LogY ^ 2) 2 4 = q11EdgeS000G021082P06LogH2 := by
  have hBridge1 : q11EdgeS000G021082P06LogY = N3.frac (-6203546899) (1093308080877) := rfl
  have hInt2 : (1093308080877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1093308080877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1195322559710948773089129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6203546899 : Int) * (-6203546899 : Int) * (1195322559710948773089129 : Int) = (38483994128092516201 : Int) * 1093308080877 * 1093308080877 := rfl
  have hBridge6 : (q11EdgeS000G021082P06LogY * q11EdgeS000G021082P06LogY) = N3.frac (38483994128092516201) (1195322559710948773089129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P06LogY ^ 2) = (q11EdgeS000G021082P06LogY * q11EdgeS000G021082P06LogY) := pow_two q11EdgeS000G021082P06LogY
  have hBridge8 : (q11EdgeS000G021082P06LogY ^ 2) = N3.frac (38483994128092516201) (1195322559710948773089129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P06LogH2 = N3.frac (11955379761967350755241695899795670434934366504699208195540161187938902048) (59775524130970678332874849948919850145568657486324686437008587897295279115) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082P06LogH3 = N3.frac (1428831801085798753531021653115920532291129500245) (10001572152277542865273449264754118847697645850487) := rfl
  have hInt19 : (1195322559710948773089129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10001572152277542865273449264754118847697645850487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11955104826194135666574969989783970029113731497264937287401717579459055823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38483994128092516201 : Int) * (1428831801085798753531021653115920532291129500245 : Int) * (11955104826194135666574969989783970029113731497264937287401717579459055823 : Int) = (54987154643017733345182002340081164127001486854181627688721695969245 : Int) * 1195322559710948773089129 * 10001572152277542865273449264754118847697645850487 := rfl
  have hBridge23 : ((q11EdgeS000G021082P06LogY ^ 2) * q11EdgeS000G021082P06LogH3) = N3.frac (54987154643017733345182002340081164127001486854181627688721695969245) (11955104826194135666574969989783970029113731497264937287401717579459055823) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11955104826194135666574969989783970029113731497264937287401717579459055823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (59775524130970678332874849948919850145568657486324686437008587897295279115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11955104826194135666574969989783970029113731497264937287401717579459055823 + (54987154643017733345182002340081164127001486854181627688721695969245 : Int) * 5) * (59775524130970678332874849948919850145568657486324686437008587897295279115 : Int) = (11955379761967350755241695899795670434934366504699208195540161187938902048 : Int) * 5 * 11955104826194135666574969989783970029113731497264937287401717579459055823 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G021082P06LogY ^ 2) * q11EdgeS000G021082P06LogH3)) = N3.frac (11955379761967350755241695899795670434934366504699208195540161187938902048) (59775524130970678332874849948919850145568657486324686437008587897295279115) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (59775524130970678332874849948919850145568657486324686437008587897295279115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (59775524130970678332874849948919850145568657486324686437008587897295279115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11955379761967350755241695899795670434934366504699208195540161187938902048 : Int) * 59775524130970678332874849948919850145568657486324686437008587897295279115 = (11955379761967350755241695899795670434934366504699208195540161187938902048 : Int) * 59775524130970678332874849948919850145568657486324686437008587897295279115 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G021082P06LogY ^ 2) * q11EdgeS000G021082P06LogH3)) = q11EdgeS000G021082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082P06LogY ^ 2) 2 3 q11EdgeS000G021082P06LogH3 q11EdgeS000G021082P06LogH2 q11EdgeS000G021082P06LogH3_exact hBridge32
theorem q11EdgeS000G021082P06LogH1_exact : hsum (q11EdgeS000G021082P06LogY ^ 2) 1 5 = q11EdgeS000G021082P06LogH1 := by
  have hBridge1 : q11EdgeS000G021082P06LogY = N3.frac (-6203546899) (1093308080877) := rfl
  have hInt2 : (1093308080877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1093308080877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1195322559710948773089129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6203546899 : Int) * (-6203546899 : Int) * (1195322559710948773089129 : Int) = (38483994128092516201 : Int) * 1093308080877 * 1093308080877 := rfl
  have hBridge6 : (q11EdgeS000G021082P06LogY * q11EdgeS000G021082P06LogY) = N3.frac (38483994128092516201) (1195322559710948773089129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P06LogY ^ 2) = (q11EdgeS000G021082P06LogY * q11EdgeS000G021082P06LogY) := pow_two q11EdgeS000G021082P06LogY
  have hBridge8 : (q11EdgeS000G021082P06LogY ^ 2) = N3.frac (38483994128092516201) (1195322559710948773089129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P06LogH1 = N3.frac (23817470928196377974460858599856553169290670221799176281538505628615352288268334841994983867826593) (71451032512295457920491047217688240284772132814181317447541886565471052543849922421199806827240835) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082P06LogH2 = N3.frac (11955379761967350755241695899795670434934366504699208195540161187938902048) (59775524130970678332874849948919850145568657486324686437008587897295279115) := rfl
  have hInt19 : (1195322559710948773089129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (59775524130970678332874849948919850145568657486324686437008587897295279115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (71451032512295457920491047217688240284772132814181317447541886565471052543849922421199806827240835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38483994128092516201 : Int) * (11955379761967350755241695899795670434934366504699208195540161187938902048 : Int) * (71451032512295457920491047217688240284772132814181317447541886565471052543849922421199806827240835 : Int) = (460090764558667630509527293806407699959283738737132357876773458334773651694034928381592079648 : Int) * 1195322559710948773089129 * 59775524130970678332874849948919850145568657486324686437008587897295279115 := rfl
  have hBridge23 : ((q11EdgeS000G021082P06LogY ^ 2) * q11EdgeS000G021082P06LogH2) = N3.frac (460090764558667630509527293806407699959283738737132357876773458334773651694034928381592079648) (71451032512295457920491047217688240284772132814181317447541886565471052543849922421199806827240835) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (71451032512295457920491047217688240284772132814181317447541886565471052543849922421199806827240835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (71451032512295457920491047217688240284772132814181317447541886565471052543849922421199806827240835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 71451032512295457920491047217688240284772132814181317447541886565471052543849922421199806827240835 + (460090764558667630509527293806407699959283738737132357876773458334773651694034928381592079648 : Int) * 3) * (71451032512295457920491047217688240284772132814181317447541886565471052543849922421199806827240835 : Int) = (23817470928196377974460858599856553169290670221799176281538505628615352288268334841994983867826593 : Int) * 3 * 71451032512295457920491047217688240284772132814181317447541886565471052543849922421199806827240835 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G021082P06LogY ^ 2) * q11EdgeS000G021082P06LogH2)) = N3.frac (23817470928196377974460858599856553169290670221799176281538505628615352288268334841994983867826593) (71451032512295457920491047217688240284772132814181317447541886565471052543849922421199806827240835) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (71451032512295457920491047217688240284772132814181317447541886565471052543849922421199806827240835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (71451032512295457920491047217688240284772132814181317447541886565471052543849922421199806827240835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23817470928196377974460858599856553169290670221799176281538505628615352288268334841994983867826593 : Int) * 71451032512295457920491047217688240284772132814181317447541886565471052543849922421199806827240835 = (23817470928196377974460858599856553169290670221799176281538505628615352288268334841994983867826593 : Int) * 71451032512295457920491047217688240284772132814181317447541886565471052543849922421199806827240835 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G021082P06LogY ^ 2) * q11EdgeS000G021082P06LogH2)) = q11EdgeS000G021082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082P06LogY ^ 2) 1 4 q11EdgeS000G021082P06LogH2 q11EdgeS000G021082P06LogH1 q11EdgeS000G021082P06LogH2_exact hBridge32
theorem q11EdgeS000G021082P06LogH0_exact : hsum (q11EdgeS000G021082P06LogY ^ 2) 0 6 = q11EdgeS000G021082P06LogH0 := by
  have hBridge1 : q11EdgeS000G021082P06LogY = N3.frac (-6203546899) (1093308080877) := rfl
  have hInt2 : (1093308080877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1093308080877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1195322559710948773089129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6203546899 : Int) * (-6203546899 : Int) * (1195322559710948773089129 : Int) = (38483994128092516201 : Int) * 1093308080877 * 1093308080877 := rfl
  have hBridge6 : (q11EdgeS000G021082P06LogY * q11EdgeS000G021082P06LogY) = N3.frac (38483994128092516201) (1195322559710948773089129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P06LogY ^ 2) = (q11EdgeS000G021082P06LogY * q11EdgeS000G021082P06LogY) := pow_two q11EdgeS000G021082P06LogY
  have hBridge8 : (q11EdgeS000G021082P06LogY ^ 2) = N3.frac (38483994128092516201) (1195322559710948773089129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P06LogH0 = N3.frac (85407947667998576349787627120560555762384149560638522519804103802987734355162147107793161090731360459284079954957114515908) (85407031076587229626166099395671560887296679401788337438563816173575142329746938761222529430721177388639777201450603382715) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082P06LogH1 = N3.frac (23817470928196377974460858599856553169290670221799176281538505628615352288268334841994983867826593) (71451032512295457920491047217688240284772132814181317447541886565471052543849922421199806827240835) := rfl
  have hInt19 : (1195322559710948773089129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (71451032512295457920491047217688240284772132814181317447541886565471052543849922421199806827240835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (85407031076587229626166099395671560887296679401788337438563816173575142329746938761222529430721177388639777201450603382715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38483994128092516201 : Int) * (23817470928196377974460858599856553169290670221799176281538505628615352288268334841994983867826593 : Int) * (85407031076587229626166099395671560887296679401788337438563816173575142329746938761222529430721177388639777201450603382715 : Int) = (916591411346723621527724888994875087470158850185081240287629412592025415208346570631660010183070644302753506511133193 : Int) * 1195322559710948773089129 * 71451032512295457920491047217688240284772132814181317447541886565471052543849922421199806827240835 := rfl
  have hBridge23 : ((q11EdgeS000G021082P06LogY ^ 2) * q11EdgeS000G021082P06LogH1) = N3.frac (916591411346723621527724888994875087470158850185081240287629412592025415208346570631660010183070644302753506511133193) (85407031076587229626166099395671560887296679401788337438563816173575142329746938761222529430721177388639777201450603382715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (85407031076587229626166099395671560887296679401788337438563816173575142329746938761222529430721177388639777201450603382715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (85407031076587229626166099395671560887296679401788337438563816173575142329746938761222529430721177388639777201450603382715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 85407031076587229626166099395671560887296679401788337438563816173575142329746938761222529430721177388639777201450603382715 + (916591411346723621527724888994875087470158850185081240287629412592025415208346570631660010183070644302753506511133193 : Int) * 1) * (85407031076587229626166099395671560887296679401788337438563816173575142329746938761222529430721177388639777201450603382715 : Int) = (85407947667998576349787627120560555762384149560638522519804103802987734355162147107793161090731360459284079954957114515908 : Int) * 1 * 85407031076587229626166099395671560887296679401788337438563816173575142329746938761222529430721177388639777201450603382715 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G021082P06LogY ^ 2) * q11EdgeS000G021082P06LogH1)) = N3.frac (85407947667998576349787627120560555762384149560638522519804103802987734355162147107793161090731360459284079954957114515908) (85407031076587229626166099395671560887296679401788337438563816173575142329746938761222529430721177388639777201450603382715) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (85407031076587229626166099395671560887296679401788337438563816173575142329746938761222529430721177388639777201450603382715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (85407031076587229626166099395671560887296679401788337438563816173575142329746938761222529430721177388639777201450603382715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (85407947667998576349787627120560555762384149560638522519804103802987734355162147107793161090731360459284079954957114515908 : Int) * 85407031076587229626166099395671560887296679401788337438563816173575142329746938761222529430721177388639777201450603382715 = (85407947667998576349787627120560555762384149560638522519804103802987734355162147107793161090731360459284079954957114515908 : Int) * 85407031076587229626166099395671560887296679401788337438563816173575142329746938761222529430721177388639777201450603382715 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G021082P06LogY ^ 2) * q11EdgeS000G021082P06LogH1)) = q11EdgeS000G021082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082P06LogY ^ 2) 0 5 q11EdgeS000G021082P06LogH1 q11EdgeS000G021082P06LogH0 q11EdgeS000G021082P06LogH1_exact hBridge32
theorem q11EdgeS000G021082P06LogP0_exact : (q11EdgeS000G021082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G021082P06LogP0 := by
  have hBridge1 : q11EdgeS000G021082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G021082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G021082P06LogP1_exact : (q11EdgeS000G021082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G021082P06LogP1 := by
  have hBridge1 : q11EdgeS000G021082P06LogP1 = N3.frac (38483994128092516201) (1195322559710948773089129) := rfl
  have hBridge2 : q11EdgeS000G021082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G021082P06LogY = N3.frac (-6203546899) (1093308080877) := rfl
  have hInt4 : (1093308080877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1093308080877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1195322559710948773089129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6203546899 : Int) * (-6203546899 : Int) * (1195322559710948773089129 : Int) = (38483994128092516201 : Int) * 1093308080877 * 1093308080877 := rfl
  have hBridge8 : (q11EdgeS000G021082P06LogY * q11EdgeS000G021082P06LogY) = N3.frac (38483994128092516201) (1195322559710948773089129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P06LogY ^ 2) = (q11EdgeS000G021082P06LogY * q11EdgeS000G021082P06LogY) := pow_two q11EdgeS000G021082P06LogY
  have hBridge10 : (q11EdgeS000G021082P06LogY ^ 2) = N3.frac (38483994128092516201) (1195322559710948773089129) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1195322559710948773089129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1195322559710948773089129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (38483994128092516201 : Int) * (1195322559710948773089129 : Int) = (38483994128092516201 : Int) * 1 * 1195322559710948773089129 := rfl
  have hBridge15 : (q11EdgeS000G021082P06LogP0 * (q11EdgeS000G021082P06LogY ^ 2)) = N3.frac (38483994128092516201) (1195322559710948773089129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1195322559710948773089129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1195322559710948773089129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38483994128092516201 : Int) * 1195322559710948773089129 = (38483994128092516201 : Int) * 1195322559710948773089129 := rfl
  have hBridge19 : (q11EdgeS000G021082P06LogP0 * (q11EdgeS000G021082P06LogY ^ 2)) = q11EdgeS000G021082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P06LogY ^ 2) 0 q11EdgeS000G021082P06LogP0 q11EdgeS000G021082P06LogP1 q11EdgeS000G021082P06LogP0_exact hBridge19
theorem q11EdgeS000G021082P06LogP2_exact : (q11EdgeS000G021082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G021082P06LogP2 := by
  have hBridge1 : q11EdgeS000G021082P06LogP2 = N3.frac (1481017804051059266256066294703447472401) (1428796021753934695039064180679159835385377978641) := rfl
  have hBridge2 : q11EdgeS000G021082P06LogP1 = N3.frac (38483994128092516201) (1195322559710948773089129) := rfl
  have hBridge3 : q11EdgeS000G021082P06LogY = N3.frac (-6203546899) (1093308080877) := rfl
  have hInt4 : (1093308080877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1093308080877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1195322559710948773089129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6203546899 : Int) * (-6203546899 : Int) * (1195322559710948773089129 : Int) = (38483994128092516201 : Int) * 1093308080877 * 1093308080877 := rfl
  have hBridge8 : (q11EdgeS000G021082P06LogY * q11EdgeS000G021082P06LogY) = N3.frac (38483994128092516201) (1195322559710948773089129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P06LogY ^ 2) = (q11EdgeS000G021082P06LogY * q11EdgeS000G021082P06LogY) := pow_two q11EdgeS000G021082P06LogY
  have hBridge10 : (q11EdgeS000G021082P06LogY ^ 2) = N3.frac (38483994128092516201) (1195322559710948773089129) := hBridge9.trans hBridge8
  have hInt11 : (1195322559710948773089129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1195322559710948773089129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1428796021753934695039064180679159835385377978641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38483994128092516201 : Int) * (38483994128092516201 : Int) * (1428796021753934695039064180679159835385377978641 : Int) = (1481017804051059266256066294703447472401 : Int) * 1195322559710948773089129 * 1195322559710948773089129 := rfl
  have hBridge15 : (q11EdgeS000G021082P06LogP1 * (q11EdgeS000G021082P06LogY ^ 2)) = N3.frac (1481017804051059266256066294703447472401) (1428796021753934695039064180679159835385377978641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1428796021753934695039064180679159835385377978641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1428796021753934695039064180679159835385377978641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1481017804051059266256066294703447472401 : Int) * 1428796021753934695039064180679159835385377978641 = (1481017804051059266256066294703447472401 : Int) * 1428796021753934695039064180679159835385377978641 := rfl
  have hBridge19 : (q11EdgeS000G021082P06LogP1 * (q11EdgeS000G021082P06LogY ^ 2)) = q11EdgeS000G021082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P06LogY ^ 2) 1 q11EdgeS000G021082P06LogP1 q11EdgeS000G021082P06LogP2 q11EdgeS000G021082P06LogP1_exact hBridge19
theorem q11EdgeS000G021082P06LogP3_exact : (q11EdgeS000G021082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G021082P06LogP3 := by
  have hBridge1 : q11EdgeS000G021082P06LogP3 = N3.frac (56995480474701437555622610243086048776026635443077592868601) (1707872118027733666653567141397710004159104499609276755343102511351293689) := rfl
  have hBridge2 : q11EdgeS000G021082P06LogP2 = N3.frac (1481017804051059266256066294703447472401) (1428796021753934695039064180679159835385377978641) := rfl
  have hBridge3 : q11EdgeS000G021082P06LogY = N3.frac (-6203546899) (1093308080877) := rfl
  have hInt4 : (1093308080877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1093308080877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1195322559710948773089129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6203546899 : Int) * (-6203546899 : Int) * (1195322559710948773089129 : Int) = (38483994128092516201 : Int) * 1093308080877 * 1093308080877 := rfl
  have hBridge8 : (q11EdgeS000G021082P06LogY * q11EdgeS000G021082P06LogY) = N3.frac (38483994128092516201) (1195322559710948773089129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P06LogY ^ 2) = (q11EdgeS000G021082P06LogY * q11EdgeS000G021082P06LogY) := pow_two q11EdgeS000G021082P06LogY
  have hBridge10 : (q11EdgeS000G021082P06LogY ^ 2) = N3.frac (38483994128092516201) (1195322559710948773089129) := hBridge9.trans hBridge8
  have hInt11 : (1428796021753934695039064180679159835385377978641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1195322559710948773089129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1707872118027733666653567141397710004159104499609276755343102511351293689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1481017804051059266256066294703447472401 : Int) * (38483994128092516201 : Int) * (1707872118027733666653567141397710004159104499609276755343102511351293689 : Int) = (56995480474701437555622610243086048776026635443077592868601 : Int) * 1428796021753934695039064180679159835385377978641 * 1195322559710948773089129 := rfl
  have hBridge15 : (q11EdgeS000G021082P06LogP2 * (q11EdgeS000G021082P06LogY ^ 2)) = N3.frac (56995480474701437555622610243086048776026635443077592868601) (1707872118027733666653567141397710004159104499609276755343102511351293689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1707872118027733666653567141397710004159104499609276755343102511351293689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1707872118027733666653567141397710004159104499609276755343102511351293689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (56995480474701437555622610243086048776026635443077592868601 : Int) * 1707872118027733666653567141397710004159104499609276755343102511351293689 = (56995480474701437555622610243086048776026635443077592868601 : Int) * 1707872118027733666653567141397710004159104499609276755343102511351293689 := rfl
  have hBridge19 : (q11EdgeS000G021082P06LogP2 * (q11EdgeS000G021082P06LogY ^ 2)) = q11EdgeS000G021082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P06LogY ^ 2) 2 q11EdgeS000G021082P06LogP2 q11EdgeS000G021082P06LogP3 q11EdgeS000G021082P06LogP2_exact hBridge19
theorem q11EdgeS000G021082P06LogP4_exact : (q11EdgeS000G021082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G021082P06LogP4 := by
  have hBridge1 : q11EdgeS000G021082P06LogP4 = N3.frac (2193413735916221780771428259590841083784724633311853446389621050215355656704801) (2041458071779870226299744206219664008136346651833751927072625330442030072681426354891423052206881) := rfl
  have hBridge2 : q11EdgeS000G021082P06LogP3 = N3.frac (56995480474701437555622610243086048776026635443077592868601) (1707872118027733666653567141397710004159104499609276755343102511351293689) := rfl
  have hBridge3 : q11EdgeS000G021082P06LogY = N3.frac (-6203546899) (1093308080877) := rfl
  have hInt4 : (1093308080877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1093308080877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1195322559710948773089129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6203546899 : Int) * (-6203546899 : Int) * (1195322559710948773089129 : Int) = (38483994128092516201 : Int) * 1093308080877 * 1093308080877 := rfl
  have hBridge8 : (q11EdgeS000G021082P06LogY * q11EdgeS000G021082P06LogY) = N3.frac (38483994128092516201) (1195322559710948773089129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P06LogY ^ 2) = (q11EdgeS000G021082P06LogY * q11EdgeS000G021082P06LogY) := pow_two q11EdgeS000G021082P06LogY
  have hBridge10 : (q11EdgeS000G021082P06LogY ^ 2) = N3.frac (38483994128092516201) (1195322559710948773089129) := hBridge9.trans hBridge8
  have hInt11 : (1707872118027733666653567141397710004159104499609276755343102511351293689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1195322559710948773089129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2041458071779870226299744206219664008136346651833751927072625330442030072681426354891423052206881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (56995480474701437555622610243086048776026635443077592868601 : Int) * (38483994128092516201 : Int) * (2041458071779870226299744206219664008136346651833751927072625330442030072681426354891423052206881 : Int) = (2193413735916221780771428259590841083784724633311853446389621050215355656704801 : Int) * 1707872118027733666653567141397710004159104499609276755343102511351293689 * 1195322559710948773089129 := rfl
  have hBridge15 : (q11EdgeS000G021082P06LogP3 * (q11EdgeS000G021082P06LogY ^ 2)) = N3.frac (2193413735916221780771428259590841083784724633311853446389621050215355656704801) (2041458071779870226299744206219664008136346651833751927072625330442030072681426354891423052206881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2041458071779870226299744206219664008136346651833751927072625330442030072681426354891423052206881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2041458071779870226299744206219664008136346651833751927072625330442030072681426354891423052206881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2193413735916221780771428259590841083784724633311853446389621050215355656704801 : Int) * 2041458071779870226299744206219664008136346651833751927072625330442030072681426354891423052206881 = (2193413735916221780771428259590841083784724633311853446389621050215355656704801 : Int) * 2041458071779870226299744206219664008136346651833751927072625330442030072681426354891423052206881 := rfl
  have hBridge19 : (q11EdgeS000G021082P06LogP3 * (q11EdgeS000G021082P06LogY ^ 2)) = q11EdgeS000G021082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P06LogY ^ 2) 3 q11EdgeS000G021082P06LogP3 q11EdgeS000G021082P06LogP4 q11EdgeS000G021082P06LogP3_exact hBridge19
theorem q11EdgeS000G021082P06LogP5_exact : (q11EdgeS000G021082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G021082P06LogP5 := by
  have hBridge1 : q11EdgeS000G021082P06LogP5 = N3.frac (84411321333477348017221534545697615342873885235936806648559870025761665133454700450630716366981001) (2440200887902492275033317125590616025351333697193952498244680462102146923707055393177786555163462211103993634327160096649) := rfl
  have hBridge2 : q11EdgeS000G021082P06LogP4 = N3.frac (2193413735916221780771428259590841083784724633311853446389621050215355656704801) (2041458071779870226299744206219664008136346651833751927072625330442030072681426354891423052206881) := rfl
  have hBridge3 : q11EdgeS000G021082P06LogY = N3.frac (-6203546899) (1093308080877) := rfl
  have hInt4 : (1093308080877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1093308080877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1195322559710948773089129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6203546899 : Int) * (-6203546899 : Int) * (1195322559710948773089129 : Int) = (38483994128092516201 : Int) * 1093308080877 * 1093308080877 := rfl
  have hBridge8 : (q11EdgeS000G021082P06LogY * q11EdgeS000G021082P06LogY) = N3.frac (38483994128092516201) (1195322559710948773089129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P06LogY ^ 2) = (q11EdgeS000G021082P06LogY * q11EdgeS000G021082P06LogY) := pow_two q11EdgeS000G021082P06LogY
  have hBridge10 : (q11EdgeS000G021082P06LogY ^ 2) = N3.frac (38483994128092516201) (1195322559710948773089129) := hBridge9.trans hBridge8
  have hInt11 : (2041458071779870226299744206219664008136346651833751927072625330442030072681426354891423052206881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1195322559710948773089129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2440200887902492275033317125590616025351333697193952498244680462102146923707055393177786555163462211103993634327160096649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2193413735916221780771428259590841083784724633311853446389621050215355656704801 : Int) * (38483994128092516201 : Int) * (2440200887902492275033317125590616025351333697193952498244680462102146923707055393177786555163462211103993634327160096649 : Int) = (84411321333477348017221534545697615342873885235936806648559870025761665133454700450630716366981001 : Int) * 2041458071779870226299744206219664008136346651833751927072625330442030072681426354891423052206881 * 1195322559710948773089129 := rfl
  have hBridge15 : (q11EdgeS000G021082P06LogP4 * (q11EdgeS000G021082P06LogY ^ 2)) = N3.frac (84411321333477348017221534545697615342873885235936806648559870025761665133454700450630716366981001) (2440200887902492275033317125590616025351333697193952498244680462102146923707055393177786555163462211103993634327160096649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2440200887902492275033317125590616025351333697193952498244680462102146923707055393177786555163462211103993634327160096649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2440200887902492275033317125590616025351333697193952498244680462102146923707055393177786555163462211103993634327160096649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (84411321333477348017221534545697615342873885235936806648559870025761665133454700450630716366981001 : Int) * 2440200887902492275033317125590616025351333697193952498244680462102146923707055393177786555163462211103993634327160096649 = (84411321333477348017221534545697615342873885235936806648559870025761665133454700450630716366981001 : Int) * 2440200887902492275033317125590616025351333697193952498244680462102146923707055393177786555163462211103993634327160096649 := rfl
  have hBridge19 : (q11EdgeS000G021082P06LogP4 * (q11EdgeS000G021082P06LogY ^ 2)) = q11EdgeS000G021082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P06LogY ^ 2) 4 q11EdgeS000G021082P06LogP4 q11EdgeS000G021082P06LogP5 q11EdgeS000G021082P06LogP4_exact hBridge19
theorem q11EdgeS000G021082P06LogP6_exact : (q11EdgeS000G021082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G021082P06LogP6 := by
  have hBridge1 : q11EdgeS000G021082P06LogP6 = N3.frac (3248484794542072805686929556689884395470319510330619965926388259755051431019210269885652829454615677503743732051697201) (2916827171536537036015836528334276112349344954617240021183407550841780800764139699909980863459650375864527097395066723067363004712113413931228721) := rfl
  have hBridge2 : q11EdgeS000G021082P06LogP5 = N3.frac (84411321333477348017221534545697615342873885235936806648559870025761665133454700450630716366981001) (2440200887902492275033317125590616025351333697193952498244680462102146923707055393177786555163462211103993634327160096649) := rfl
  have hBridge3 : q11EdgeS000G021082P06LogY = N3.frac (-6203546899) (1093308080877) := rfl
  have hInt4 : (1093308080877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1093308080877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1195322559710948773089129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6203546899 : Int) * (-6203546899 : Int) * (1195322559710948773089129 : Int) = (38483994128092516201 : Int) * 1093308080877 * 1093308080877 := rfl
  have hBridge8 : (q11EdgeS000G021082P06LogY * q11EdgeS000G021082P06LogY) = N3.frac (38483994128092516201) (1195322559710948773089129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P06LogY ^ 2) = (q11EdgeS000G021082P06LogY * q11EdgeS000G021082P06LogY) := pow_two q11EdgeS000G021082P06LogY
  have hBridge10 : (q11EdgeS000G021082P06LogY ^ 2) = N3.frac (38483994128092516201) (1195322559710948773089129) := hBridge9.trans hBridge8
  have hInt11 : (2440200887902492275033317125590616025351333697193952498244680462102146923707055393177786555163462211103993634327160096649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1195322559710948773089129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2916827171536537036015836528334276112349344954617240021183407550841780800764139699909980863459650375864527097395066723067363004712113413931228721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (84411321333477348017221534545697615342873885235936806648559870025761665133454700450630716366981001 : Int) * (38483994128092516201 : Int) * (2916827171536537036015836528334276112349344954617240021183407550841780800764139699909980863459650375864527097395066723067363004712113413931228721 : Int) = (3248484794542072805686929556689884395470319510330619965926388259755051431019210269885652829454615677503743732051697201 : Int) * 2440200887902492275033317125590616025351333697193952498244680462102146923707055393177786555163462211103993634327160096649 * 1195322559710948773089129 := rfl
  have hBridge15 : (q11EdgeS000G021082P06LogP5 * (q11EdgeS000G021082P06LogY ^ 2)) = N3.frac (3248484794542072805686929556689884395470319510330619965926388259755051431019210269885652829454615677503743732051697201) (2916827171536537036015836528334276112349344954617240021183407550841780800764139699909980863459650375864527097395066723067363004712113413931228721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2916827171536537036015836528334276112349344954617240021183407550841780800764139699909980863459650375864527097395066723067363004712113413931228721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2916827171536537036015836528334276112349344954617240021183407550841780800764139699909980863459650375864527097395066723067363004712113413931228721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3248484794542072805686929556689884395470319510330619965926388259755051431019210269885652829454615677503743732051697201 : Int) * 2916827171536537036015836528334276112349344954617240021183407550841780800764139699909980863459650375864527097395066723067363004712113413931228721 = (3248484794542072805686929556689884395470319510330619965926388259755051431019210269885652829454615677503743732051697201 : Int) * 2916827171536537036015836528334276112349344954617240021183407550841780800764139699909980863459650375864527097395066723067363004712113413931228721 := rfl
  have hBridge19 : (q11EdgeS000G021082P06LogP5 * (q11EdgeS000G021082P06LogY ^ 2)) = q11EdgeS000G021082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P06LogY ^ 2) 5 q11EdgeS000G021082P06LogP5 q11EdgeS000G021082P06LogP6 q11EdgeS000G021082P06LogP5_exact hBridge19
def q11EdgeS000G021082P06LogPositive : QI := ⟨((374822878951 : Rat) / 549755813888), ((46852859869 : Rat) / 68719476736)⟩
theorem q11EdgeS000G021082P06LogPositive_exact : logPos q11EdgeS000G021082P06LogArgument q11EdgeS000G021082P06LogK = q11EdgeS000G021082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G021082P06LogArgument q11EdgeS000G021082P06LogK q11EdgeS000G021082P06LogDown q11EdgeS000G021082P06LogUp q11EdgeS000G021082P06LogY q11EdgeS000G021082P06LogH0 q11EdgeS000G021082P06LogP6 q11EdgeS000G021082P06LogPositive
    q11EdgeS000G021082P06LogDown_exact q11EdgeS000G021082P06LogUp_exact q11EdgeS000G021082P06LogY_exact q11EdgeS000G021082P06LogH0_exact q11EdgeS000G021082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082P06LogDown = N3.frac (543552266989) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G021082P06LogUp = N3.frac (1087104533979) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G021082P06LogY = N3.frac (-6203546899) (1093308080877) := rfl
  have hBridge7 : q11EdgeS000G021082P06LogH0 = N3.frac (85407947667998576349787627120560555762384149560638522519804103802987734355162147107793161090731360459284079954957114515908) (85407031076587229626166099395671560887296679401788337438563816173575142329746938761222529430721177388639777201450603382715) := rfl
  have hBridge8 : q11EdgeS000G021082P06LogP6 = N3.frac (3248484794542072805686929556689884395470319510330619965926388259755051431019210269885652829454615677503743732051697201) (2916827171536537036015836528334276112349344954617240021183407550841780800764139699909980863459650375864527097395066723067363004712113413931228721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (543552266989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 543552266988 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G021082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1093308080877 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1093308080876 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-6203546899 : Int) * 1 < (0 : Int) * 1093308080877 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6203546898 rfl
  have hBridge16 : q11EdgeS000G021082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G021082P06LogY) = N3.frac (6203546899) (1093308080877) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-6203546899) (1093308080877))
  have hInt18 : (1093308080877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (85407031076587229626166099395671560887296679401788337438563816173575142329746938761222529430721177388639777201450603382715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (93376197239745883229269776273518503714297387845303943606716695751824852380487752326097847398237421776855641193582817004869821003841055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-6203546899 : Int) * (85407947667998576349787627120560555762384149560638522519804103802987734355162147107793161090731360459284079954957114515908 : Int) * (93376197239745883229269776273518503714297387845303943606716695751824852380487752326097847398237421776855641193582817004869821003841055 : Int) = (-529832208905766849851139773532321734841454771853651318837672414234498666394001902332732083217813988819242969964642267433148959569292 : Int) * 1093308080877 * 85407031076587229626166099395671560887296679401788337438563816173575142329746938761222529430721177388639777201450603382715 := rfl
  have hBridge22 : (q11EdgeS000G021082P06LogY * q11EdgeS000G021082P06LogH0) = N3.frac (-529832208905766849851139773532321734841454771853651318837672414234498666394001902332732083217813988819242969964642267433148959569292) (93376197239745883229269776273518503714297387845303943606716695751824852380487752326097847398237421776855641193582817004869821003841055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (93376197239745883229269776273518503714297387845303943606716695751824852380487752326097847398237421776855641193582817004869821003841055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (93376197239745883229269776273518503714297387845303943606716695751824852380487752326097847398237421776855641193582817004869821003841055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-529832208905766849851139773532321734841454771853651318837672414234498666394001902332732083217813988819242969964642267433148959569292 : Int) * (93376197239745883229269776273518503714297387845303943606716695751824852380487752326097847398237421776855641193582817004869821003841055 : Int) = (-1059664417811533699702279547064643469682909543707302637675344828468997332788003804665464166435627977638485939929284534866297919138584 : Int) * 1 * 93376197239745883229269776273518503714297387845303943606716695751824852380487752326097847398237421776855641193582817004869821003841055 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G021082P06LogY * q11EdgeS000G021082P06LogH0)) = N3.frac (-1059664417811533699702279547064643469682909543707302637675344828468997332788003804665464166435627977638485939929284534866297919138584) (93376197239745883229269776273518503714297387845303943606716695751824852380487752326097847398237421776855641193582817004869821003841055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1093308080877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2916827171536537036015836528334276112349344954617240021183407550841780800764139699909980863459650375864527097395066723067363004712113413931228721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3188990717162499386132908064972901649931686772120637347658510135846178173152545870430507867486865727161837840594163664884143873474909024459920389015053268317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6203546899 : Int) * (3248484794542072805686929556689884395470319510330619965926388259755051431019210269885652829454615677503743732051697201 : Int) * (3188990717162499386132908064972901649931686772120637347658510135846178173152545870430507867486865727161837840594163664884143873474909024459920389015053268317 : Int) = (20152127773630127878751381416234977046188390244850715954370131551073455804484734279178094694753756947415133489859993078950529699 : Int) * 1093308080877 * 2916827171536537036015836528334276112349344954617240021183407550841780800764139699909980863459650375864527097395066723067363004712113413931228721 := rfl
  have hBridge32 : ((-q11EdgeS000G021082P06LogY) * q11EdgeS000G021082P06LogP6) = N3.frac (20152127773630127878751381416234977046188390244850715954370131551073455804484734279178094694753756947415133489859993078950529699) (3188990717162499386132908064972901649931686772120637347658510135846178173152545870430507867486865727161837840594163664884143873474909024459920389015053268317) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1093308080877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1093308080877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1195322559710948773089129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-6203546899 : Int) * (-6203546899 : Int) * (1195322559710948773089129 : Int) = (38483994128092516201 : Int) * 1093308080877 * 1093308080877 := rfl
  have hBridge37 : (q11EdgeS000G021082P06LogY * q11EdgeS000G021082P06LogY) = N3.frac (38483994128092516201) (1195322559710948773089129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G021082P06LogY ^ 2) = (q11EdgeS000G021082P06LogY * q11EdgeS000G021082P06LogY) := pow_two q11EdgeS000G021082P06LogY
  have hBridge39 : (q11EdgeS000G021082P06LogY ^ 2) = N3.frac (38483994128092516201) (1195322559710948773089129) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1195322559710948773089129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1195322559710948773089129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1195322559710948773089129 - (38483994128092516201 : Int) * 1) * (1195322559710948773089129 : Int) = (1195284075716820680572928 : Int) * 1 * 1195322559710948773089129 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G021082P06LogY ^ 2)) = N3.frac (1195284075716820680572928) (1195322559710948773089129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3188990717162499386132908064972901649931686772120637347658510135846178173152545870430507867486865727161837840594163664884143873474909024459920389015053268317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1195322559710948773089129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3188888046047462872156066926695097086461099763185427311466457455858828870243086745026037779017328600061746242466096340730013994671288327346194556145887084544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1195284075716820680572928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (20152127773630127878751381416234977046188390244850715954370131551073455804484734279178094694753756947415133489859993078950529699 : Int) * 1195322559710948773089129 * (3188888046047462872156066926695097086461099763185427311466457455858828870243086745026037779017328600061746242466096340730013994671288327346194556145887084544 : Int) = (20152127773630127878751381416234977046188390244850715954370131551073455804484734279178094694753756947415133489859993078950529699 : Int) * 3188990717162499386132908064972901649931686772120637347658510135846178173152545870430507867486865727161837840594163664884143873474909024459920389015053268317 * (1195284075716820680572928 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G021082P06LogY) * q11EdgeS000G021082P06LogP6) / ((1 : Rat) - (q11EdgeS000G021082P06LogY ^ 2))) = N3.frac (20152127773630127878751381416234977046188390244850715954370131551073455804484734279178094694753756947415133489859993078950529699) (3188888046047462872156066926695097086461099763185427311466457455858828870243086745026037779017328600061746242466096340730013994671288327346194556145887084544) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3188888046047462872156066926695097086461099763185427311466457455858828870243086745026037779017328600061746242466096340730013994671288327346194556145887084544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1594444023023731436078033463347548543230549881592713655733228727929414435121543372513018889508664300030873121233048170365006997335644163673097278072943542272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (20152127773630127878751381416234977046188390244850715954370131551073455804484734279178094694753756947415133489859993078950529699 : Int) * (1594444023023731436078033463347548543230549881592713655733228727929414435121543372513018889508664300030873121233048170365006997335644163673097278072943542272 : Int) = (20152127773630127878751381416234977046188390244850715954370131551073455804484734279178094694753756947415133489859993078950529699 : Int) * 1 * 3188888046047462872156066926695097086461099763185427311466457455858828870243086745026037779017328600061746242466096340730013994671288327346194556145887084544 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G021082P06LogY) * q11EdgeS000G021082P06LogP6) / ((1 : Rat) - (q11EdgeS000G021082P06LogY ^ 2)))) = N3.frac (20152127773630127878751381416234977046188390244850715954370131551073455804484734279178094694753756947415133489859993078950529699) (1594444023023731436078033463347548543230549881592713655733228727929414435121543372513018889508664300030873121233048170365006997335644163673097278072943542272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G021082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G021082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G021082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G021082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1087104533979 : Int) * 549755813888 - (543552266989 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G021082P06LogUp - q11EdgeS000G021082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1087104533978 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (543552266989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1087104533978 : Int) = (1 : Int) * 1099511627776 * (543552266989 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G021082P06LogUp - q11EdgeS000G021082P06LogDown) / q11EdgeS000G021082P06LogDown) = N3.frac (1) (1087104533978) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (93376197239745883229269776273518503714297387845303943606716695751824852380487752326097847398237421776855641193582817004869821003841055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1594444023023731436078033463347548543230549881592713655733228727929414435121543372513018889508664300030873121233048170365006997335644163673097278072943542272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (55805540805830600262731171217164199013069245855744977950663005477529505229254018037955661132803250501080559243156685962775244906747545728558404732553023979520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1059664417811533699702279547064643469682909543707302637675344828468997332788003804665464166435627977638485939929284534866297919138584 : Int) * 1594444023023731436078033463347548543230549881592713655733228727929414435121543372513018889508664300030873121233048170365006997335644163673097278072943542272 - (20152127773630127878751381416234977046188390244850715954370131551073455804484734279178094694753756947415133489859993078950529699 : Int) * 93376197239745883229269776273518503714297387845303943606716695751824852380487752326097847398237421776855641193582817004869821003841055) * (55805540805830600262731171217164199013069245855744977950663005477529505229254018037955661132803250501080559243156685962775244906747545728558404732553023979520 : Int) = (-633300002106930975867273049623330240499416690503883330226265741798579122507108202227159058090624090354532413878411405452621254029597515505691323429943866441 : Int) * 93376197239745883229269776273518503714297387845303943606716695751824852380487752326097847398237421776855641193582817004869821003841055 * 1594444023023731436078033463347548543230549881592713655733228727929414435121543372513018889508664300030873121233048170365006997335644163673097278072943542272 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G021082P06LogY * q11EdgeS000G021082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G021082P06LogY) * q11EdgeS000G021082P06LogP6) / ((1 : Rat) - (q11EdgeS000G021082P06LogY ^ 2))))) = N3.frac (-633300002106930975867273049623330240499416690503883330226265741798579122507108202227159058090624090354532413878411405452621254029597515505691323429943866441) (55805540805830600262731171217164199013069245855744977950663005477529505229254018037955661132803250501080559243156685962775244906747545728558404732553023979520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G021082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (55805540805830600262731171217164199013069245855744977950663005477529505229254018037955661132803250501080559243156685962775244906747545728558404732553023979520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (5322031097968158746979825135914249326044964395117280764643002078774405024457361034198347199707341241939598011317890735890888682055239270072784875159552000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-633300002106930975867273049623330240499416690503883330226265741798579122507108202227159058090624090354532413878411405452621254029597515505691323429943866441 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 55805540805830600262731171217164199013069245855744977950663005477529505229254018037955661132803250501080559243156685962775244906747545728558404732553023979520) * (5322031097968158746979825135914249326044964395117280764643002078774405024457361034198347199707341241939598011317890735890888682055239270072784875159552000000000000000000000 : Int) = (3628554655750038906827538715310387522035038579635663970277780748453463550220107321814775569105256692165123082041692143062915285885840590620262163765032914806459989373335559 : Int) * 55805540805830600262731171217164199013069245855744977950663005477529505229254018037955661132803250501080559243156685962775244906747545728558404732553023979520 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G021082P06LogY * q11EdgeS000G021082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G021082P06LogY) * q11EdgeS000G021082P06LogP6) / ((1 : Rat) - (q11EdgeS000G021082P06LogY ^ 2))))) + ((q11EdgeS000G021082P06LogK : Rat) * L2.lo)) = N3.frac (3628554655750038906827538715310387522035038579635663970277780748453463550220107321814775569105256692165123082041692143062915285885840590620262163765032914806459989373335559) (5322031097968158746979825135914249326044964395117280764643002078774405024457361034198347199707341241939598011317890735890888682055239270072784875159552000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (93376197239745883229269776273518503714297387845303943606716695751824852380487752326097847398237421776855641193582817004869821003841055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1594444023023731436078033463347548543230549881592713655733228727929414435121543372513018889508664300030873121233048170365006997335644163673097278072943542272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (18601846935276866754243723739054733004356415285248325983554335159176501743084672679318553710934416833693519747718895320925081635582515242852801577517674659840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1059664417811533699702279547064643469682909543707302637675344828468997332788003804665464166435627977638485939929284534866297919138584 : Int) * 1594444023023731436078033463347548543230549881592713655733228727929414435121543372513018889508664300030873121233048170365006997335644163673097278072943542272 + (20152127773630127878751381416234977046188390244850715954370131551073455804484734279178094694753756947415133489859993078950529699 : Int) * 93376197239745883229269776273518503714297387845303943606716695751824852380487752326097847398237421776855641193582817004869821003841055) * (18601846935276866754243723739054733004356415285248325983554335159176501743084672679318553710934416833693519747718895320925081635582515242852801577517674659840 : Int) = (-211100000702310325289091016070893765448435912997095543696605782855130601789186028473749949838494061346867004778648258939952755903512723738497269301135595837 : Int) * 93376197239745883229269776273518503714297387845303943606716695751824852380487752326097847398237421776855641193582817004869821003841055 * 1594444023023731436078033463347548543230549881592713655733228727929414435121543372513018889508664300030873121233048170365006997335644163673097278072943542272 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G021082P06LogY * q11EdgeS000G021082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G021082P06LogY) * q11EdgeS000G021082P06LogP6) / ((1 : Rat) - (q11EdgeS000G021082P06LogY ^ 2))))) = N3.frac (-211100000702310325289091016070893765448435912997095543696605782855130601789186028473749949838494061346867004778648258939952755903512723738497269301135595837) (18601846935276866754243723739054733004356415285248325983554335159176501743084672679318553710934416833693519747718895320925081635582515242852801577517674659840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (18601846935276866754243723739054733004356415285248325983554335159176501743084672679318553710934416833693519747718895320925081635582515242852801577517674659840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1087104533978 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (18601846935276866754243723739054733004356415285248325983554335159176501743084672679318553710934416833693519747718895320925081635582515242852801577517674659840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-211100000702310325289091016070893765448435912997095543696605782855130601789186028473749949838494061346867004778648258939952755903512723738497269301135595837 : Int) * 1087104533978 + (1 : Int) * 18601846935276866754243723739054733004356415285248325983554335159176501743084672679318553710934416833693519747718895320925081635582515242852801577517674659840) * (18601846935276866754243723739054733004356415285248325983554335159176501743084672679318553710934416833693519747718895320925081635582515242852801577517674659840 : Int) = (-211100000685198956185323377038558893595379967426801706537616626803048404703691847213196450328344165587019392423450256224665348795098065436678763845897738557 : Int) * 18601846935276866754243723739054733004356415285248325983554335159176501743084672679318553710934416833693519747718895320925081635582515242852801577517674659840 * 1087104533978 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G021082P06LogY * q11EdgeS000G021082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G021082P06LogY) * q11EdgeS000G021082P06LogP6) / ((1 : Rat) - (q11EdgeS000G021082P06LogY ^ 2))))) + ((q11EdgeS000G021082P06LogUp - q11EdgeS000G021082P06LogDown) / q11EdgeS000G021082P06LogDown)) = N3.frac (-211100000685198956185323377038558893595379967426801706537616626803048404703691847213196450328344165587019392423450256224665348795098065436678763845897738557) (18601846935276866754243723739054733004356415285248325983554335159176501743084672679318553710934416833693519747718895320925081635582515242852801577517674659840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G021082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (18601846935276866754243723739054733004356415285248325983554335159176501743084672679318553710934416833693519747718895320925081635582515242852801577517674659840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1774010365989386248993275045304749775348321465039093588214334026258135008152453678066115733235780413979866003772630245296962894018413090024261625053184000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-211100000685198956185323377038558893595379967426801706537616626803048404703691847213196450328344165587019392423450256224665348795098065436678763845897738557 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 18601846935276866754243723739054733004356415285248325983554335159176501743084672679318553710934416833693519747718895320925081635582515242852801577517674659840) * (1774010365989386248993275045304749775348321465039093588214334026258135008152453678066115733235780413979866003772630245296962894018413090024261625053184000000000000000000000 : Int) = (1209518218584978169600901311835178795592948090115900110963389948786054256525125128964029956939569537610015580065738604651231777032781341446582491020197224084839639756008787 : Int) * 18601846935276866754243723739054733004356415285248325983554335159176501743084672679318553710934416833693519747718895320925081635582515242852801577517674659840 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G021082P06LogY * q11EdgeS000G021082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G021082P06LogY) * q11EdgeS000G021082P06LogP6) / ((1 : Rat) - (q11EdgeS000G021082P06LogY ^ 2))))) + ((q11EdgeS000G021082P06LogUp - q11EdgeS000G021082P06LogDown) / q11EdgeS000G021082P06LogDown)) + ((q11EdgeS000G021082P06LogK : Rat) * L2.hi)) = N3.frac (1209518218584978169600901311835178795592948090115900110963389948786054256525125128964029956939569537610015580065738604651231777032781341446582491020197224084839639756008787) (1774010365989386248993275045304749775348321465039093588214334026258135008152453678066115733235780413979866003772630245296962894018413090024261625053184000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (5322031097968158746979825135914249326044964395117280764643002078774405024457361034198347199707341241939598011317890735890888682055239270072784875159552000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (749645757902 : Int) * 5322031097968158746979825135914249326044964395117280764643002078774405024457361034198347199707341241939598011317890735890888682055239270072784875159552000000000000000000000 ≤ (3628554655750038906827538715310387522035038579635663970277780748453463550220107321814775569105256692165123082041692143062915285885840590620262163765032914806459989373335559 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3555020478137025458716441729734294693868969994548215813502940849138865729517232834688383573639926011438747157626093128719236259271604726370412734288850916091842646752886784 rfl
  have hInt115 : (3628554655750038906827538715310387522035038579635663970277780748453463550220107321814775569105256692165123082041692143062915285885840590620262163765032914806459989373335559 : Int) * 1099511627776 < ((749645757902 : Int)+1) * 5322031097968158746979825135914249326044964395117280764643002078774405024457361034198347199707341241939598011317890735890888682055239270072784875159552000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1767010619831133288263383406179954632175994400569064951140061229635539294940128199509963626067415230500850853691797607171652422783634543702372140870701083908157353247113215 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G021082P06LogY * q11EdgeS000G021082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G021082P06LogY) * q11EdgeS000G021082P06LogP6) / ((1 : Rat) - (q11EdgeS000G021082P06LogY ^ 2))))) + ((q11EdgeS000G021082P06LogK : Rat) * L2.lo))) = N3.frac (749645757902) 1099511627776 := root129_rdn_cert (749645757902 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1774010365989386248993275045304749775348321465039093588214334026258135008152453678066115733235780413979866003772630245296962894018413090024261625053184000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((749645757904 : Int)-1) * 1774010365989386248993275045304749775348321465039093588214334026258135008152453678066115733235780413979866003772630245296962894018413090024261625053184000000000000000000000 < (1209518218584978169600901311835178795592948090115900110963389948786054256525125128964029956939569537610015580065738604651231777032781341446582491020197224084839639756008787 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1205253558942059565015404415640099191889037043693686610110669454450578726349206322604114526712136138283852764376225938268957938038994682925420382765512232058664871329267711 rfl
  have hInt119 : (1209518218584978169600901311835178795592948090115900110963389948786054256525125128964029956939569537610015580065738604651231777032781341446582491020197224084839639756008787 : Int) * 1099511627776 ≤ (749645757904 : Int) * 1774010365989386248993275045304749775348321465039093588214334026258135008152453678066115733235780413979866003772630245296962894018413090024261625053184000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 568756807047326683977870629664650583459284421345406978103664571807556281803247355462001206523644275696013239396404307028004955979418407098841242287671767941335128670732288 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G021082P06LogY * q11EdgeS000G021082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G021082P06LogY) * q11EdgeS000G021082P06LogP6) / ((1 : Rat) - (q11EdgeS000G021082P06LogY ^ 2))))) + ((q11EdgeS000G021082P06LogUp - q11EdgeS000G021082P06LogDown) / q11EdgeS000G021082P06LogDown)) + ((q11EdgeS000G021082P06LogK : Rat) * L2.hi))) = N3.frac (749645757904) 1099511627776 := root129_rup_cert (749645757904 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G021082P06LogPositive.lo = N3.frac (374822878951) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G021082P06LogPositive.hi = N3.frac (46852859869) (68719476736) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (749645757902 : Int) * 549755813888 = (374822878951 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G021082P06LogY * q11EdgeS000G021082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G021082P06LogY) * q11EdgeS000G021082P06LogP6) / ((1 : Rat) - (q11EdgeS000G021082P06LogY ^ 2))))) + ((q11EdgeS000G021082P06LogK : Rat) * L2.lo))) = q11EdgeS000G021082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (749645757904 : Int) * 68719476736 = (46852859869 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G021082P06LogY * q11EdgeS000G021082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G021082P06LogY) * q11EdgeS000G021082P06LogP6) / ((1 : Rat) - (q11EdgeS000G021082P06LogY ^ 2))))) + ((q11EdgeS000G021082P06LogUp - q11EdgeS000G021082P06LogDown) / q11EdgeS000G021082P06LogDown)) + ((q11EdgeS000G021082P06LogK : Rat) * L2.hi))) = q11EdgeS000G021082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G021082P06LogValue : QI := ⟨((374822878951 : Rat) / 549755813888), ((46852859869 : Rat) / 68719476736)⟩
theorem q11EdgeS000G021082P06LogValue_exact : logI q11EdgeS000G021082P06LogArgument = q11EdgeS000G021082P06LogValue := by
  refine q11LogI082_exact q11EdgeS000G021082P06LogArgument q11EdgeS000G021082P06LogK q11EdgeS000G021082P06LogPositive q11EdgeS000G021082P06LogValue q11EdgeS000G021082P06LogK_exact q11EdgeS000G021082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082P06LogArgument = N3.frac (193213614664534339332641966483660847000481) (97709378136278240986551522360162025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97709378136278240986551522360162025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97709378136278240986551522360162024999999 rfl
  have hInt7 : (0 : Int) * 97709378136278240986551522360162025000000 < (193213614664534339332641966483660847000481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 193213614664534339332641966483660847000480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G021082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G021082P06LogPositive.lo = N3.frac (374822878951) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G021082P06LogPositive.hi = N3.frac (46852859869) (68719476736) := rfl
  have hBridge11 : q11EdgeS000G021082P06LogValue.lo = N3.frac (374822878951) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G021082P06LogValue.hi = N3.frac (46852859869) (68719476736) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (374822878951 : Int) * 549755813888 = (374822878951 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G021082P06LogPositive.lo = q11EdgeS000G021082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (46852859869 : Int) * 68719476736 = (46852859869 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS000G021082P06LogPositive.hi = q11EdgeS000G021082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G021082P06AtanMagnitude : Rat := ((439402240522510383441 : Rat) / 11801935787500000000)
def q11EdgeS000G021082P06AtanReduced : Rat := ((11801935787500000000 : Rat) / 439402240522510383441)
def q11EdgeS000G021082P06AtanRatio : Rat := ((11801935787500000000 : Rat) / 439402240522510383441)
def q11EdgeS000G021082P06AtanDown : Rat := ((7382965101 : Rat) / 274877906944)
def q11EdgeS000G021082P06AtanUp : Rat := ((29531860405 : Rat) / 1099511627776)
def q11EdgeS000G021082P06AtanIndex : Nat := 0
theorem q11EdgeS000G021082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G021082P06AtanArgument = q11EdgeS000G021082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS000G021082P06AtanArgument = N3.frac (439402240522510383441) (11801935787500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11801935787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11801935787499999999 rfl
  have hInt5 : (0 : Int) * 11801935787500000000 ≤ (439402240522510383441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 439402240522510383441 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G021082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G021082P06AtanMagnitude = N3.frac (439402240522510383441) (11801935787500000000) := rfl
  have hInt8 : (11801935787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11801935787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (439402240522510383441 : Int) * 11801935787500000000 = (439402240522510383441 : Int) * 11801935787500000000 := rfl
  have hBridge11 : q11EdgeS000G021082P06AtanArgument = q11EdgeS000G021082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G021082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS000G021082P06AtanMagnitude = q11EdgeS000G021082P06AtanReduced := by
  have hBridge1 : q11EdgeS000G021082P06AtanMagnitude = N3.frac (439402240522510383441) (11801935787500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11801935787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11801935787499999999 rfl
  have hInt5 : (1 : Int) * 11801935787500000000 < (439402240522510383441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 427600304735010383440 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G021082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (11801935787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (439402240522510383441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (439402240522510383441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 11801935787500000000 * (439402240522510383441 : Int) = (11801935787500000000 : Int) * 1 * (439402240522510383441 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G021082P06AtanMagnitude) = N3.frac (11801935787500000000) (439402240522510383441) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G021082P06AtanReduced = N3.frac (11801935787500000000) (439402240522510383441) := rfl
  have hInt14 : (439402240522510383441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (439402240522510383441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11801935787500000000 : Int) * 439402240522510383441 = (11801935787500000000 : Int) * 439402240522510383441 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G021082P06AtanMagnitude) = q11EdgeS000G021082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G021082P06AtanIndex_exact : atIdx q11EdgeS000G021082P06AtanReduced = q11EdgeS000G021082P06AtanIndex := by
  have hBridge1 : q11EdgeS000G021082P06AtanReduced = N3.frac (11801935787500000000) (439402240522510383441) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (439402240522510383441 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 439402240522510383440 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (11801935787500000000 : Int) * 8 < (1 : Int) * 439402240522510383441 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 344986754222510383440 rfl
  have hBridge13 : q11EdgeS000G021082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G021082P06AtanIndex]
theorem q11EdgeS000G021082P06AtanRatio_exact : (q11EdgeS000G021082P06AtanReduced - (q11EdgeS000G021082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS000G021082P06AtanReduced * ((q11EdgeS000G021082P06AtanIndex : Rat) / 4)) = q11EdgeS000G021082P06AtanRatio := by
  have hBridge1 : q11EdgeS000G021082P06AtanReduced = N3.frac (11801935787500000000) (439402240522510383441) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G021082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G021082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G021082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G021082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (439402240522510383441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (439402240522510383441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((11801935787500000000 : Int) * 1 - (0 : Int) * 439402240522510383441) * (439402240522510383441 : Int) = (11801935787500000000 : Int) * 439402240522510383441 * 1 := rfl
  have hBridge16 : (q11EdgeS000G021082P06AtanReduced - ((q11EdgeS000G021082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (11801935787500000000) (439402240522510383441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (439402240522510383441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11801935787500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 439402240522510383441 * 1 := rfl
  have hBridge22 : (q11EdgeS000G021082P06AtanReduced * ((q11EdgeS000G021082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G021082P06AtanReduced * ((q11EdgeS000G021082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (439402240522510383441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (439402240522510383441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (11801935787500000000 : Int) * 1 * (439402240522510383441 : Int) = (11801935787500000000 : Int) * 439402240522510383441 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G021082P06AtanReduced - ((q11EdgeS000G021082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G021082P06AtanReduced * ((q11EdgeS000G021082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (11801935787500000000) (439402240522510383441) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G021082P06AtanRatio = N3.frac (11801935787500000000) (439402240522510383441) := rfl
  have hInt35 : (439402240522510383441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (439402240522510383441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (11801935787500000000 : Int) * 439402240522510383441 = (11801935787500000000 : Int) * 439402240522510383441 := rfl
  have hBridge38 : ((q11EdgeS000G021082P06AtanReduced - ((q11EdgeS000G021082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G021082P06AtanReduced * ((q11EdgeS000G021082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G021082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G021082P06AtanDown_exact : rdn q11EdgeS000G021082P06AtanRatio = q11EdgeS000G021082P06AtanDown := by
  have hBridge1 : q11EdgeS000G021082P06AtanRatio = N3.frac (11801935787500000000) (439402240522510383441) := rfl
  have hInt2 : 0 < (439402240522510383441 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (29531860404 : Int) * 439402240522510383441 ≤ (11801935787500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 306344770179874829836 rfl
  have hInt4 : (11801935787500000000 : Int) * 1099511627776 < ((29531860404 : Int)+1) * 439402240522510383441 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133057470342635553604 rfl
  have hBridge5 : (rdn q11EdgeS000G021082P06AtanRatio) = N3.frac (29531860404) 1099511627776 := root129_rdn_cert (29531860404 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G021082P06AtanDown = N3.frac (7382965101) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29531860404 : Int) * 274877906944 = (7382965101 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G021082P06AtanRatio) = q11EdgeS000G021082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G021082P06AtanUp_exact : rup q11EdgeS000G021082P06AtanRatio = q11EdgeS000G021082P06AtanUp := by
  have hBridge1 : q11EdgeS000G021082P06AtanRatio = N3.frac (11801935787500000000) (439402240522510383441) := rfl
  have hInt2 : 0 < (439402240522510383441 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((29531860405 : Int)-1) * 439402240522510383441 < (11801935787500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 306344770179874829835 rfl
  have hInt4 : (11801935787500000000 : Int) * 1099511627776 ≤ (29531860405 : Int) * 439402240522510383441 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 133057470342635553605 rfl
  have hBridge5 : (rup q11EdgeS000G021082P06AtanRatio) = N3.frac (29531860405) 1099511627776 := root129_rup_cert (29531860405 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G021082P06AtanUp = N3.frac (29531860405) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29531860405 : Int) * 1099511627776 = (29531860405 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G021082P06AtanRatio) = q11EdgeS000G021082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G021082P06AtanH0 : Rat := ((947882880641172721071172112283121477123908196109673522282203041363186455577634727212693107194433377049957387285988677 : Rat) / (385 * 2 ^ 380))
def q11EdgeS000G021082P06AtanH1 : Rat := ((12542713000981531005572095867895614457362035657106057925122437069245706088393618193219071757449 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS000G021082P06AtanH2 : Rat := ((33197548625248946334582540954645296312762324661293916216912501778478837 : Rat) / (385 * 2 ^ 228))
def q11EdgeS000G021082P06AtanH3 : Rat := ((62763683040466177763034603401796052768493000055 : Rat) / (77 * 2 ^ 152))
def q11EdgeS000G021082P06AtanH4 : Rat := ((830645927421914302148687 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G021082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G021082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G021082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G021082P06AtanP1 : Rat := ((54508173682583940201 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G021082P06AtanP2 : Rat := ((2971140998210736464916360966322343920401 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G021082P06AtanP3 : Rat := ((161951469565916643138486221247384964481417314826152087940601 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G021082P06AtanP4 : Rat := ((8827678831248691505417587273659871247139424504949628332797680537751486224000801 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G021082P06AtanP5 : Rat := ((481180650947773282063622697048705664234349683807009926045928679182038341317014408768811040760101001 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G021082P06AtanP6 : Rat := ((26228278494560024695914874915678778691885891407637124683476007775263658331444241999485259992967122340042528253304241201 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G021082P06AtanH6_exact : hsum (-q11EdgeS000G021082P06AtanDown ^ 2) 6 0 = q11EdgeS000G021082P06AtanH6 := by
  have hBridge1 : q11EdgeS000G021082P06AtanDown = N3.frac (7382965101) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7382965101 : Int) * (7382965101 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (54508173682583940201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G021082P06AtanDown * q11EdgeS000G021082P06AtanDown) = N3.frac (54508173682583940201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P06AtanDown ^ 2) = (q11EdgeS000G021082P06AtanDown * q11EdgeS000G021082P06AtanDown) := pow_two q11EdgeS000G021082P06AtanDown
  have hBridge8 : (q11EdgeS000G021082P06AtanDown ^ 2) = N3.frac (54508173682583940201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082P06AtanDown ^ 2)) = N3.frac (-54508173682583940201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (54508173682583940201) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G021082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G021082P06AtanH5_exact : hsum (-q11EdgeS000G021082P06AtanDown ^ 2) 5 1 = q11EdgeS000G021082P06AtanH5 := by
  have hBridge1 : q11EdgeS000G021082P06AtanDown = N3.frac (7382965101) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7382965101 : Int) * (7382965101 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (54508173682583940201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G021082P06AtanDown * q11EdgeS000G021082P06AtanDown) = N3.frac (54508173682583940201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P06AtanDown ^ 2) = (q11EdgeS000G021082P06AtanDown * q11EdgeS000G021082P06AtanDown) := pow_two q11EdgeS000G021082P06AtanDown
  have hBridge8 : (q11EdgeS000G021082P06AtanDown ^ 2) = N3.frac (54508173682583940201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082P06AtanDown ^ 2)) = N3.frac (-54508173682583940201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (54508173682583940201) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-54508173682583940201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G021082P06AtanDown ^ 2)) * q11EdgeS000G021082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G021082P06AtanDown ^ 2)) * q11EdgeS000G021082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G021082P06AtanDown ^ 2)) * q11EdgeS000G021082P06AtanH6)) = q11EdgeS000G021082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082P06AtanDown ^ 2) 5 0 q11EdgeS000G021082P06AtanH6 q11EdgeS000G021082P06AtanH5 q11EdgeS000G021082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f86268707aef4186 : q11EdgeS000G021082P06AtanH4 = N3.frac (830645927421914302148687) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G021082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P06AtanH4_exact : hsum (-q11EdgeS000G021082P06AtanDown ^ 2) 4 2 = q11EdgeS000G021082P06AtanH4 := by
  have hBridge1 : q11EdgeS000G021082P06AtanDown = N3.frac (7382965101) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7382965101 : Int) * (7382965101 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (54508173682583940201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G021082P06AtanDown * q11EdgeS000G021082P06AtanDown) = N3.frac (54508173682583940201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P06AtanDown ^ 2) = (q11EdgeS000G021082P06AtanDown * q11EdgeS000G021082P06AtanDown) := pow_two q11EdgeS000G021082P06AtanDown
  have hBridge8 : (q11EdgeS000G021082P06AtanDown ^ 2) = N3.frac (54508173682583940201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082P06AtanDown ^ 2)) = N3.frac (-54508173682583940201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (54508173682583940201) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082P06AtanH4 = N3.frac (830645927421914302148687) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f86268707aef4186
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-54508173682583940201 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-54508173682583940201 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G021082P06AtanDown ^ 2)) * q11EdgeS000G021082P06AtanH5) = N3.frac (-54508173682583940201) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-54508173682583940201 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830645927421914302148687 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G021082P06AtanDown ^ 2)) * q11EdgeS000G021082P06AtanH5)) = N3.frac (830645927421914302148687) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830645927421914302148687 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830645927421914302148687 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G021082P06AtanDown ^ 2)) * q11EdgeS000G021082P06AtanH5)) = q11EdgeS000G021082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082P06AtanDown ^ 2) 4 1 q11EdgeS000G021082P06AtanH5 q11EdgeS000G021082P06AtanH4 q11EdgeS000G021082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_561c130bfdb05868 : q11EdgeS000G021082P06AtanH3 = N3.frac (62763683040466177763034603401796052768493000055) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G021082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P06AtanH3_exact : hsum (-q11EdgeS000G021082P06AtanDown ^ 2) 3 3 = q11EdgeS000G021082P06AtanH3 := by
  have hBridge1 : q11EdgeS000G021082P06AtanDown = N3.frac (7382965101) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7382965101 : Int) * (7382965101 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (54508173682583940201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G021082P06AtanDown * q11EdgeS000G021082P06AtanDown) = N3.frac (54508173682583940201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P06AtanDown ^ 2) = (q11EdgeS000G021082P06AtanDown * q11EdgeS000G021082P06AtanDown) := pow_two q11EdgeS000G021082P06AtanDown
  have hBridge8 : (q11EdgeS000G021082P06AtanDown ^ 2) = N3.frac (54508173682583940201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082P06AtanDown ^ 2)) = N3.frac (-54508173682583940201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (54508173682583940201) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082P06AtanH3 = N3.frac (62763683040466177763034603401796052768493000055) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_561c130bfdb05868
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082P06AtanH4 = N3.frac (830645927421914302148687) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f86268707aef4186
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-54508173682583940201 : Int) * (830645927421914302148687 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-5030776942293857647139893425961890335407343 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G021082P06AtanDown ^ 2)) * q11EdgeS000G021082P06AtanH4) = N3.frac (-5030776942293857647139893425961890335407343) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-5030776942293857647139893425961890335407343 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62763683040466177763034603401796052768493000055 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G021082P06AtanDown ^ 2)) * q11EdgeS000G021082P06AtanH4)) = N3.frac (62763683040466177763034603401796052768493000055) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62763683040466177763034603401796052768493000055 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62763683040466177763034603401796052768493000055 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G021082P06AtanDown ^ 2)) * q11EdgeS000G021082P06AtanH4)) = q11EdgeS000G021082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082P06AtanDown ^ 2) 3 2 q11EdgeS000G021082P06AtanH4 q11EdgeS000G021082P06AtanH3 q11EdgeS000G021082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8779748c8bd65457 : q11EdgeS000G021082P06AtanH2 = N3.frac (33197548625248946334582540954645296312762324661293916216912501778478837) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G021082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P06AtanH2_exact : hsum (-q11EdgeS000G021082P06AtanDown ^ 2) 2 4 = q11EdgeS000G021082P06AtanH2 := by
  have hBridge1 : q11EdgeS000G021082P06AtanDown = N3.frac (7382965101) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7382965101 : Int) * (7382965101 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (54508173682583940201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G021082P06AtanDown * q11EdgeS000G021082P06AtanDown) = N3.frac (54508173682583940201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P06AtanDown ^ 2) = (q11EdgeS000G021082P06AtanDown * q11EdgeS000G021082P06AtanDown) := pow_two q11EdgeS000G021082P06AtanDown
  have hBridge8 : (q11EdgeS000G021082P06AtanDown ^ 2) = N3.frac (54508173682583940201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082P06AtanDown ^ 2)) = N3.frac (-54508173682583940201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (54508173682583940201) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082P06AtanH2 = N3.frac (33197548625248946334582540954645296312762324661293916216912501778478837) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8779748c8bd65457
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082P06AtanH3 = N3.frac (62763683040466177763034603401796052768493000055) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_561c130bfdb05868
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-54508173682583940201 : Int) * (62763683040466177763034603401796052768493000055 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-3421133736128378489444326512577735431727453455213815961429209711055 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G021082P06AtanDown ^ 2)) * q11EdgeS000G021082P06AtanH3) = N3.frac (-3421133736128378489444326512577735431727453455213815961429209711055) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-3421133736128378489444326512577735431727453455213815961429209711055 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33197548625248946334582540954645296312762324661293916216912501778478837 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G021082P06AtanDown ^ 2)) * q11EdgeS000G021082P06AtanH3)) = N3.frac (33197548625248946334582540954645296312762324661293916216912501778478837) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33197548625248946334582540954645296312762324661293916216912501778478837 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33197548625248946334582540954645296312762324661293916216912501778478837 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G021082P06AtanDown ^ 2)) * q11EdgeS000G021082P06AtanH3)) = q11EdgeS000G021082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082P06AtanDown ^ 2) 2 3 q11EdgeS000G021082P06AtanH3 q11EdgeS000G021082P06AtanH2 q11EdgeS000G021082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_981d4d1bc6b33f25 : q11EdgeS000G021082P06AtanH1 = N3.frac (12542713000981531005572095867895614457362035657106057925122437069245706088393618193219071757449) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G021082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P06AtanH1_exact : hsum (-q11EdgeS000G021082P06AtanDown ^ 2) 1 5 = q11EdgeS000G021082P06AtanH1 := by
  have hBridge1 : q11EdgeS000G021082P06AtanDown = N3.frac (7382965101) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7382965101 : Int) * (7382965101 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (54508173682583940201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G021082P06AtanDown * q11EdgeS000G021082P06AtanDown) = N3.frac (54508173682583940201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P06AtanDown ^ 2) = (q11EdgeS000G021082P06AtanDown * q11EdgeS000G021082P06AtanDown) := pow_two q11EdgeS000G021082P06AtanDown
  have hBridge8 : (q11EdgeS000G021082P06AtanDown ^ 2) = N3.frac (54508173682583940201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082P06AtanDown ^ 2)) = N3.frac (-54508173682583940201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (54508173682583940201) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082P06AtanH1 = N3.frac (12542713000981531005572095867895614457362035657106057925122437069245706088393618193219071757449) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_981d4d1bc6b33f25
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082P06AtanH2 = N3.frac (33197548625248946334582540954645296312762324661293916216912501778478837) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8779748c8bd65457
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-54508173682583940201 : Int) * (33197548625248946334582540954645296312762324661293916216912501778478837 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-1809537746301095280509857568718338238336549292036459598729366259094239382845305623552026237 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G021082P06AtanDown ^ 2)) * q11EdgeS000G021082P06AtanH2) = N3.frac (-1809537746301095280509857568718338238336549292036459598729366259094239382845305623552026237) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-1809537746301095280509857568718338238336549292036459598729366259094239382845305623552026237 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12542713000981531005572095867895614457362035657106057925122437069245706088393618193219071757449 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G021082P06AtanDown ^ 2)) * q11EdgeS000G021082P06AtanH2)) = N3.frac (12542713000981531005572095867895614457362035657106057925122437069245706088393618193219071757449) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12542713000981531005572095867895614457362035657106057925122437069245706088393618193219071757449 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12542713000981531005572095867895614457362035657106057925122437069245706088393618193219071757449 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G021082P06AtanDown ^ 2)) * q11EdgeS000G021082P06AtanH2)) = q11EdgeS000G021082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082P06AtanDown ^ 2) 1 4 q11EdgeS000G021082P06AtanH2 q11EdgeS000G021082P06AtanH1 q11EdgeS000G021082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a56f86b1677d3381 : q11EdgeS000G021082P06AtanH0 = N3.frac (947882880641172721071172112283121477123908196109673522282203041363186455577634727212693107194433377049957387285988677) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G021082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P06AtanH0_exact : hsum (-q11EdgeS000G021082P06AtanDown ^ 2) 0 6 = q11EdgeS000G021082P06AtanH0 := by
  have hBridge1 : q11EdgeS000G021082P06AtanDown = N3.frac (7382965101) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7382965101 : Int) * (7382965101 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (54508173682583940201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G021082P06AtanDown * q11EdgeS000G021082P06AtanDown) = N3.frac (54508173682583940201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P06AtanDown ^ 2) = (q11EdgeS000G021082P06AtanDown * q11EdgeS000G021082P06AtanDown) := pow_two q11EdgeS000G021082P06AtanDown
  have hBridge8 : (q11EdgeS000G021082P06AtanDown ^ 2) = N3.frac (54508173682583940201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082P06AtanDown ^ 2)) = N3.frac (-54508173682583940201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (54508173682583940201) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082P06AtanH0 = N3.frac (947882880641172721071172112283121477123908196109673522282203041363186455577634727212693107194433377049957387285988677) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_a56f86b1677d3381
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082P06AtanH1 = N3.frac (12542713000981531005572095867895614457362035657106057925122437069245706088393618193219071757449) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_981d4d1bc6b33f25
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-54508173682583940201 : Int) * (12542713000981531005572095867895614457362035657106057925122437069245706088393618193219071757449 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-227893459569434974292290126584230060823030085901288165302768676476224549016903124462674563734905556952098730769083 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G021082P06AtanDown ^ 2)) * q11EdgeS000G021082P06AtanH1) = N3.frac (-227893459569434974292290126584230060823030085901288165302768676476224549016903124462674563734905556952098730769083) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-227893459569434974292290126584230060823030085901288165302768676476224549016903124462674563734905556952098730769083 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (947882880641172721071172112283121477123908196109673522282203041363186455577634727212693107194433377049957387285988677 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G021082P06AtanDown ^ 2)) * q11EdgeS000G021082P06AtanH1)) = N3.frac (947882880641172721071172112283121477123908196109673522282203041363186455577634727212693107194433377049957387285988677) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (947882880641172721071172112283121477123908196109673522282203041363186455577634727212693107194433377049957387285988677 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (947882880641172721071172112283121477123908196109673522282203041363186455577634727212693107194433377049957387285988677 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G021082P06AtanDown ^ 2)) * q11EdgeS000G021082P06AtanH1)) = q11EdgeS000G021082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082P06AtanDown ^ 2) 0 5 q11EdgeS000G021082P06AtanH1 q11EdgeS000G021082P06AtanH0 q11EdgeS000G021082P06AtanH1_exact hBridge33
theorem q11EdgeS000G021082P06AtanP0_exact : (q11EdgeS000G021082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G021082P06AtanP0 := by
  have hBridge1 : q11EdgeS000G021082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G021082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8bc324b92c7fa9c6 : q11EdgeS000G021082P06AtanP1 = N3.frac (54508173682583940201) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G021082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P06AtanP1_exact : (q11EdgeS000G021082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G021082P06AtanP1 := by
  have hBridge1 : q11EdgeS000G021082P06AtanP1 = N3.frac (54508173682583940201) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8bc324b92c7fa9c6
  have hBridge2 : q11EdgeS000G021082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G021082P06AtanDown = N3.frac (7382965101) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7382965101 : Int) * (7382965101 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (54508173682583940201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G021082P06AtanDown * q11EdgeS000G021082P06AtanDown) = N3.frac (54508173682583940201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P06AtanDown ^ 2) = (q11EdgeS000G021082P06AtanDown * q11EdgeS000G021082P06AtanDown) := pow_two q11EdgeS000G021082P06AtanDown
  have hBridge10 : (q11EdgeS000G021082P06AtanDown ^ 2) = N3.frac (54508173682583940201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (54508173682583940201 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (54508173682583940201 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082P06AtanP0 * (q11EdgeS000G021082P06AtanDown ^ 2)) = N3.frac (54508173682583940201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (54508173682583940201 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (54508173682583940201 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082P06AtanP0 * (q11EdgeS000G021082P06AtanDown ^ 2)) = q11EdgeS000G021082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P06AtanDown ^ 2) 0 q11EdgeS000G021082P06AtanP0 q11EdgeS000G021082P06AtanP1 q11EdgeS000G021082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8f2ebf6279b6dfda : q11EdgeS000G021082P06AtanP2 = N3.frac (2971140998210736464916360966322343920401) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G021082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P06AtanP2_exact : (q11EdgeS000G021082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G021082P06AtanP2 := by
  have hBridge1 : q11EdgeS000G021082P06AtanP2 = N3.frac (2971140998210736464916360966322343920401) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_8f2ebf6279b6dfda
  have hBridge2 : q11EdgeS000G021082P06AtanP1 = N3.frac (54508173682583940201) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8bc324b92c7fa9c6
  have hBridge3 : q11EdgeS000G021082P06AtanDown = N3.frac (7382965101) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7382965101 : Int) * (7382965101 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (54508173682583940201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G021082P06AtanDown * q11EdgeS000G021082P06AtanDown) = N3.frac (54508173682583940201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P06AtanDown ^ 2) = (q11EdgeS000G021082P06AtanDown * q11EdgeS000G021082P06AtanDown) := pow_two q11EdgeS000G021082P06AtanDown
  have hBridge10 : (q11EdgeS000G021082P06AtanDown ^ 2) = N3.frac (54508173682583940201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (54508173682583940201 : Int) * (54508173682583940201 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (2971140998210736464916360966322343920401 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082P06AtanP1 * (q11EdgeS000G021082P06AtanDown ^ 2)) = N3.frac (2971140998210736464916360966322343920401) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2971140998210736464916360966322343920401 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (2971140998210736464916360966322343920401 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082P06AtanP1 * (q11EdgeS000G021082P06AtanDown ^ 2)) = q11EdgeS000G021082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P06AtanDown ^ 2) 1 q11EdgeS000G021082P06AtanP1 q11EdgeS000G021082P06AtanP2 q11EdgeS000G021082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_23113e6c053e467a : q11EdgeS000G021082P06AtanP3 = N3.frac (161951469565916643138486221247384964481417314826152087940601) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G021082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P06AtanP3_exact : (q11EdgeS000G021082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G021082P06AtanP3 := by
  have hBridge1 : q11EdgeS000G021082P06AtanP3 = N3.frac (161951469565916643138486221247384964481417314826152087940601) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_23113e6c053e467a
  have hBridge2 : q11EdgeS000G021082P06AtanP2 = N3.frac (2971140998210736464916360966322343920401) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_8f2ebf6279b6dfda
  have hBridge3 : q11EdgeS000G021082P06AtanDown = N3.frac (7382965101) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7382965101 : Int) * (7382965101 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (54508173682583940201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G021082P06AtanDown * q11EdgeS000G021082P06AtanDown) = N3.frac (54508173682583940201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P06AtanDown ^ 2) = (q11EdgeS000G021082P06AtanDown * q11EdgeS000G021082P06AtanDown) := pow_two q11EdgeS000G021082P06AtanDown
  have hBridge10 : (q11EdgeS000G021082P06AtanDown ^ 2) = N3.frac (54508173682583940201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2971140998210736464916360966322343920401 : Int) * (54508173682583940201 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (161951469565916643138486221247384964481417314826152087940601 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082P06AtanP2 * (q11EdgeS000G021082P06AtanDown ^ 2)) = N3.frac (161951469565916643138486221247384964481417314826152087940601) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (161951469565916643138486221247384964481417314826152087940601 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (161951469565916643138486221247384964481417314826152087940601 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082P06AtanP2 * (q11EdgeS000G021082P06AtanDown ^ 2)) = q11EdgeS000G021082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P06AtanDown ^ 2) 2 q11EdgeS000G021082P06AtanP2 q11EdgeS000G021082P06AtanP3 q11EdgeS000G021082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e9da5f19336139fc : q11EdgeS000G021082P06AtanP4 = N3.frac (8827678831248691505417587273659871247139424504949628332797680537751486224000801) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G021082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P06AtanP4_exact : (q11EdgeS000G021082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G021082P06AtanP4 := by
  have hBridge1 : q11EdgeS000G021082P06AtanP4 = N3.frac (8827678831248691505417587273659871247139424504949628332797680537751486224000801) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e9da5f19336139fc
  have hBridge2 : q11EdgeS000G021082P06AtanP3 = N3.frac (161951469565916643138486221247384964481417314826152087940601) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_23113e6c053e467a
  have hBridge3 : q11EdgeS000G021082P06AtanDown = N3.frac (7382965101) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7382965101 : Int) * (7382965101 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (54508173682583940201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G021082P06AtanDown * q11EdgeS000G021082P06AtanDown) = N3.frac (54508173682583940201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P06AtanDown ^ 2) = (q11EdgeS000G021082P06AtanDown * q11EdgeS000G021082P06AtanDown) := pow_two q11EdgeS000G021082P06AtanDown
  have hBridge10 : (q11EdgeS000G021082P06AtanDown ^ 2) = N3.frac (54508173682583940201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (161951469565916643138486221247384964481417314826152087940601 : Int) * (54508173682583940201 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (8827678831248691505417587273659871247139424504949628332797680537751486224000801 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082P06AtanP3 * (q11EdgeS000G021082P06AtanDown ^ 2)) = N3.frac (8827678831248691505417587273659871247139424504949628332797680537751486224000801) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8827678831248691505417587273659871247139424504949628332797680537751486224000801 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (8827678831248691505417587273659871247139424504949628332797680537751486224000801 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082P06AtanP3 * (q11EdgeS000G021082P06AtanDown ^ 2)) = q11EdgeS000G021082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P06AtanDown ^ 2) 3 q11EdgeS000G021082P06AtanP3 q11EdgeS000G021082P06AtanP4 q11EdgeS000G021082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ac2d600d5980c69f : q11EdgeS000G021082P06AtanP5 = N3.frac (481180650947773282063622697048705664234349683807009926045928679182038341317014408768811040760101001) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G021082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P06AtanP5_exact : (q11EdgeS000G021082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G021082P06AtanP5 := by
  have hBridge1 : q11EdgeS000G021082P06AtanP5 = N3.frac (481180650947773282063622697048705664234349683807009926045928679182038341317014408768811040760101001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ac2d600d5980c69f
  have hBridge2 : q11EdgeS000G021082P06AtanP4 = N3.frac (8827678831248691505417587273659871247139424504949628332797680537751486224000801) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e9da5f19336139fc
  have hBridge3 : q11EdgeS000G021082P06AtanDown = N3.frac (7382965101) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7382965101 : Int) * (7382965101 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (54508173682583940201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G021082P06AtanDown * q11EdgeS000G021082P06AtanDown) = N3.frac (54508173682583940201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P06AtanDown ^ 2) = (q11EdgeS000G021082P06AtanDown * q11EdgeS000G021082P06AtanDown) := pow_two q11EdgeS000G021082P06AtanDown
  have hBridge10 : (q11EdgeS000G021082P06AtanDown ^ 2) = N3.frac (54508173682583940201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8827678831248691505417587273659871247139424504949628332797680537751486224000801 : Int) * (54508173682583940201 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (481180650947773282063622697048705664234349683807009926045928679182038341317014408768811040760101001 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082P06AtanP4 * (q11EdgeS000G021082P06AtanDown ^ 2)) = N3.frac (481180650947773282063622697048705664234349683807009926045928679182038341317014408768811040760101001) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (481180650947773282063622697048705664234349683807009926045928679182038341317014408768811040760101001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (481180650947773282063622697048705664234349683807009926045928679182038341317014408768811040760101001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082P06AtanP4 * (q11EdgeS000G021082P06AtanDown ^ 2)) = q11EdgeS000G021082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P06AtanDown ^ 2) 4 q11EdgeS000G021082P06AtanP4 q11EdgeS000G021082P06AtanP5 q11EdgeS000G021082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3bbf0f8199d63bdb : q11EdgeS000G021082P06AtanP6 = N3.frac (26228278494560024695914874915678778691885891407637124683476007775263658331444241999485259992967122340042528253304241201) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G021082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P06AtanP6_exact : (q11EdgeS000G021082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G021082P06AtanP6 := by
  have hBridge1 : q11EdgeS000G021082P06AtanP6 = N3.frac (26228278494560024695914874915678778691885891407637124683476007775263658331444241999485259992967122340042528253304241201) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_3bbf0f8199d63bdb
  have hBridge2 : q11EdgeS000G021082P06AtanP5 = N3.frac (481180650947773282063622697048705664234349683807009926045928679182038341317014408768811040760101001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ac2d600d5980c69f
  have hBridge3 : q11EdgeS000G021082P06AtanDown = N3.frac (7382965101) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7382965101 : Int) * (7382965101 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (54508173682583940201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G021082P06AtanDown * q11EdgeS000G021082P06AtanDown) = N3.frac (54508173682583940201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P06AtanDown ^ 2) = (q11EdgeS000G021082P06AtanDown * q11EdgeS000G021082P06AtanDown) := pow_two q11EdgeS000G021082P06AtanDown
  have hBridge10 : (q11EdgeS000G021082P06AtanDown ^ 2) = N3.frac (54508173682583940201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (481180650947773282063622697048705664234349683807009926045928679182038341317014408768811040760101001 : Int) * (54508173682583940201 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (26228278494560024695914874915678778691885891407637124683476007775263658331444241999485259992967122340042528253304241201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082P06AtanP5 * (q11EdgeS000G021082P06AtanDown ^ 2)) = N3.frac (26228278494560024695914874915678778691885891407637124683476007775263658331444241999485259992967122340042528253304241201) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26228278494560024695914874915678778691885891407637124683476007775263658331444241999485259992967122340042528253304241201 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (26228278494560024695914874915678778691885891407637124683476007775263658331444241999485259992967122340042528253304241201 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082P06AtanP5 * (q11EdgeS000G021082P06AtanDown ^ 2)) = q11EdgeS000G021082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P06AtanDown ^ 2) 5 q11EdgeS000G021082P06AtanP5 q11EdgeS000G021082P06AtanP6 q11EdgeS000G021082P06AtanP5_exact hBridge19
def q11EdgeS000G021082P06AtanSeries : QI := ⟨((6873984017085390836462182564760701873419171839542122427871849200513477270035991871777186380823733604257863911486365961263799522285118232485780934207651 : Rat) / (5005 * 2 ^ 494)), ((6873984017318211816777656061825638295685178449238593118949752817048226916073302806862863708835252483421887220365619994835955913932250845635606162069341 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS000G021082P06AtanShifted : QI := ⟨((6873984017085390836462182564760701873419171839542122427871849200513477270035991871777186380823733604257863911486365961263799522285118232485780934207651 : Rat) / (5005 * 2 ^ 494)), ((6873984017318211816777656061825638295685178449238593118949752817048226916073302806862863708835252483421887220365619994835955913932250845635606162069341 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS000G021082P06AtanPositive : QI := ⟨((7538474764778537197022496209775157004958380108163020211536446069482511707086986770541570252203602528718304674527642919854216494433493894569904558209386435662204994007 : Rat) / (95462799072265625 * 2 ^ 494)), ((7538474764782977904831857102480703885120769534151123599194209818444333404352852354656386768021174463478652078360533910135714613172535186646788612282544026874346372649 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS000G021082P06AtanValue : QI := ⟨((53049502007 : Rat) / 34359738368), ((848792032113 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_53fbc151fea00f4d : q11EdgeS000G021082P06AtanSeries.lo = N3.frac (6873984017085390836462182564760701873419171839542122427871849200513477270035991871777186380823733604257863911486365961263799522285118232485780934207651) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G021082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_69551455eac5040f : q11EdgeS000G021082P06AtanSeries.hi = N3.frac (6873984017318211816777656061825638295685178449238593118949752817048226916073302806862863708835252483421887220365619994835955913932250845635606162069341) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G021082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P06AtanSeries_exact : atser q11EdgeS000G021082P06AtanRatio = q11EdgeS000G021082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G021082P06AtanRatio q11EdgeS000G021082P06AtanDown q11EdgeS000G021082P06AtanUp q11EdgeS000G021082P06AtanH0 q11EdgeS000G021082P06AtanP6 q11EdgeS000G021082P06AtanSeries
    q11EdgeS000G021082P06AtanDown_exact q11EdgeS000G021082P06AtanUp_exact q11EdgeS000G021082P06AtanH0_exact q11EdgeS000G021082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082P06AtanDown = N3.frac (7382965101) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G021082P06AtanUp = N3.frac (29531860405) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G021082P06AtanH0 = N3.frac (947882880641172721071172112283121477123908196109673522282203041363186455577634727212693107194433377049957387285988677) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_a56f86b1677d3381
  have hBridge7 : q11EdgeS000G021082P06AtanP6 = N3.frac (26228278494560024695914874915678778691885891407637124683476007775263658331444241999485259992967122340042528253304241201) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_3bbf0f8199d63bdb
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (7382965101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7382965101 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G021082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (7382965101 : Int) * (947882880641172721071172112283121477123908196109673522282203041363186455577634727212693107194433377049957387285988677 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (6998186227609126703381671042150739296949384064605583583513250927780465067685563987136968214639753644229409723869595508572161377 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G021082P06AtanDown * q11EdgeS000G021082P06AtanH0) = N3.frac (6998186227609126703381671042150739296949384064605583583513250927780465067685563987136968214639753644229409723869595508572161377) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (7382965101 : Int) * (26228278494560024695914874915678778691885891407637124683476007775263658331444241999485259992967122340042528253304241201 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (193642464784645480679637658769236740808495968136860656410089036775576240534640729609598134491987769676931440949951700722269326301 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G021082P06AtanDown * q11EdgeS000G021082P06AtanP6) = N3.frac (193642464784645480679637658769236740808495968136860656410089036775576240534640729609598134491987769676931440949951700722269326301) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (193642464784645480679637658769236740808495968136860656410089036775576240534640729609598134491987769676931440949951700722269326301 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (193642464784645480679637658769236740808495968136860656410089036775576240534640729609598134491987769676931440949951700722269326301 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G021082P06AtanDown * q11EdgeS000G021082P06AtanP6) / (13 : Rat)) = N3.frac (193642464784645480679637658769236740808495968136860656410089036775576240534640729609598134491987769676931440949951700722269326301) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((6998186227609126703381671042150739296949384064605583583513250927780465067685563987136968214639753644229409723869595508572161377 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (193642464784645480679637658769236740808495968136860656410089036775576240534640729609598134491987769676931440949951700722269326301 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (6873984017085390836462182564760701873419171839542122427871849200513477270035991871777186380823733604257863911486365961263799522285118232485780934207651 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G021082P06AtanDown * q11EdgeS000G021082P06AtanH0) - ((q11EdgeS000G021082P06AtanDown * q11EdgeS000G021082P06AtanP6) / (13 : Rat))) = N3.frac (6873984017085390836462182564760701873419171839542122427871849200513477270035991871777186380823733604257863911486365961263799522285118232485780934207651) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((6998186227609126703381671042150739296949384064605583583513250927780465067685563987136968214639753644229409723869595508572161377 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (193642464784645480679637658769236740808495968136860656410089036775576240534640729609598134491987769676931440949951700722269326301 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (6873984017085390836611287262644878893542492836794434718294391095978859975471760430094380086035406966057254475045196543915036731816581042041928315459421 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G021082P06AtanDown * q11EdgeS000G021082P06AtanH0) + ((q11EdgeS000G021082P06AtanDown * q11EdgeS000G021082P06AtanP6) / (13 : Rat))) = N3.frac (6873984017085390836611287262644878893542492836794434718294391095978859975471760430094380086035406966057254475045196543915036731816581042041928315459421) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((29531860405 : Int) * 274877906944 - (7382965101 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G021082P06AtanUp - q11EdgeS000G021082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((6873984017085390836611287262644878893542492836794434718294391095978859975471760430094380086035406966057254475045196543915036731816581042041928315459421 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (6873984017318211816777656061825638295685178449238593118949752817048226916073302806862863708835252483421887220365619994835955913932250845635606162069341 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G021082P06AtanDown * q11EdgeS000G021082P06AtanH0) + ((q11EdgeS000G021082P06AtanDown * q11EdgeS000G021082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G021082P06AtanUp - q11EdgeS000G021082P06AtanDown)) = N3.frac (6873984017318211816777656061825638295685178449238593118949752817048226916073302806862863708835252483421887220365619994835955913932250845635606162069341) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G021082P06AtanSeries.lo = N3.frac (6873984017085390836462182564760701873419171839542122427871849200513477270035991871777186380823733604257863911486365961263799522285118232485780934207651) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_53fbc151fea00f4d
  have hBridge52 : q11EdgeS000G021082P06AtanSeries.hi = N3.frac (6873984017318211816777656061825638295685178449238593118949752817048226916073302806862863708835252483421887220365619994835955913932250845635606162069341) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_69551455eac5040f
  have hInt53 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (6873984017085390836462182564760701873419171839542122427871849200513477270035991871777186380823733604257863911486365961263799522285118232485780934207651 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (6873984017085390836462182564760701873419171839542122427871849200513477270035991871777186380823733604257863911486365961263799522285118232485780934207651 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G021082P06AtanDown * q11EdgeS000G021082P06AtanH0) - ((q11EdgeS000G021082P06AtanDown * q11EdgeS000G021082P06AtanP6) / (13 : Rat))) = q11EdgeS000G021082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (6873984017318211816777656061825638295685178449238593118949752817048226916073302806862863708835252483421887220365619994835955913932250845635606162069341 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (6873984017318211816777656061825638295685178449238593118949752817048226916073302806862863708835252483421887220365619994835955913932250845635606162069341 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G021082P06AtanDown * q11EdgeS000G021082P06AtanH0) + ((q11EdgeS000G021082P06AtanDown * q11EdgeS000G021082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G021082P06AtanUp - q11EdgeS000G021082P06AtanDown)) = q11EdgeS000G021082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4eb9062b9e12e261 : q11EdgeS000G021082P06AtanShifted.lo = N3.frac (6873984017085390836462182564760701873419171839542122427871849200513477270035991871777186380823733604257863911486365961263799522285118232485780934207651) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G021082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d2a8f014a72369dd : q11EdgeS000G021082P06AtanShifted.hi = N3.frac (6873984017318211816777656061825638295685178449238593118949752817048226916073302806862863708835252483421887220365619994835955913932250845635606162069341) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G021082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P06AtanShifted_exact : atanS q11EdgeS000G021082P06AtanReduced = q11EdgeS000G021082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G021082P06AtanReduced q11EdgeS000G021082P06AtanRatio q11EdgeS000G021082P06AtanIndex q11EdgeS000G021082P06AtanSeries q11EdgeS000G021082P06AtanShifted
    q11EdgeS000G021082P06AtanIndex_exact q11EdgeS000G021082P06AtanRatio_exact q11EdgeS000G021082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082P06AtanSeries.lo = N3.frac (6873984017085390836462182564760701873419171839542122427871849200513477270035991871777186380823733604257863911486365961263799522285118232485780934207651) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_53fbc151fea00f4d
  have hBridge5 : q11EdgeS000G021082P06AtanSeries.hi = N3.frac (6873984017318211816777656061825638295685178449238593118949752817048226916073302806862863708835252483421887220365619994835955913932250845635606162069341) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_69551455eac5040f
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (6873984017085390836462182564760701873419171839542122427871849200513477270035991871777186380823733604257863911486365961263799522285118232485780934207651 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (6873984017085390836462182564760701873419171839542122427871849200513477270035991871777186380823733604257863911486365961263799522285118232485780934207651 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G021082P06AtanSeries.lo) = N3.frac (6873984017085390836462182564760701873419171839542122427871849200513477270035991871777186380823733604257863911486365961263799522285118232485780934207651) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (6873984017318211816777656061825638295685178449238593118949752817048226916073302806862863708835252483421887220365619994835955913932250845635606162069341 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (6873984017318211816777656061825638295685178449238593118949752817048226916073302806862863708835252483421887220365619994835955913932250845635606162069341 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G021082P06AtanSeries.hi) = N3.frac (6873984017318211816777656061825638295685178449238593118949752817048226916073302806862863708835252483421887220365619994835955913932250845635606162069341) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G021082P06AtanShifted.lo = N3.frac (6873984017085390836462182564760701873419171839542122427871849200513477270035991871777186380823733604257863911486365961263799522285118232485780934207651) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4eb9062b9e12e261
  have hBridge17 : q11EdgeS000G021082P06AtanShifted.hi = N3.frac (6873984017318211816777656061825638295685178449238593118949752817048226916073302806862863708835252483421887220365619994835955913932250845635606162069341) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d2a8f014a72369dd
  have hInt18 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (6873984017085390836462182564760701873419171839542122427871849200513477270035991871777186380823733604257863911486365961263799522285118232485780934207651 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (6873984017085390836462182564760701873419171839542122427871849200513477270035991871777186380823733604257863911486365961263799522285118232485780934207651 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G021082P06AtanSeries.lo) = q11EdgeS000G021082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (6873984017318211816777656061825638295685178449238593118949752817048226916073302806862863708835252483421887220365619994835955913932250845635606162069341 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (6873984017318211816777656061825638295685178449238593118949752817048226916073302806862863708835252483421887220365619994835955913932250845635606162069341 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G021082P06AtanSeries.hi) = q11EdgeS000G021082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G021082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_3b567d373c5b22e1 : q11EdgeS000G021082P06AtanPositive.lo = N3.frac (7538474764778537197022496209775157004958380108163020211536446069482511707086986770541570252203602528718304674527642919854216494433493894569904558209386435662204994007) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G021082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_540eb71692550651 : q11EdgeS000G021082P06AtanPositive.hi = N3.frac (7538474764782977904831857102480703885120769534151123599194209818444333404352852354656386768021174463478652078360533910135714613172535186646788612282544026874346372649) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G021082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P06AtanPositive_exact : atanP q11EdgeS000G021082P06AtanMagnitude = q11EdgeS000G021082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G021082P06AtanMagnitude q11EdgeS000G021082P06AtanReduced q11EdgeS000G021082P06AtanShifted q11EdgeS000G021082P06AtanPositive
    q11EdgeS000G021082P06AtanReduced_exact q11EdgeS000G021082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082P06AtanMagnitude = N3.frac (439402240522510383441) (11801935787500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11801935787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11801935787499999999 rfl
  have hInt7 : (1 : Int) * 11801935787500000000 < (439402240522510383441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 427600304735010383440 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G021082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G021082P06AtanShifted.lo = N3.frac (6873984017085390836462182564760701873419171839542122427871849200513477270035991871777186380823733604257863911486365961263799522285118232485780934207651) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4eb9062b9e12e261
  have hBridge24 : q11EdgeS000G021082P06AtanShifted.hi = N3.frac (6873984017318211816777656061825638295685178449238593118949752817048226916073302806862863708835252483421887220365619994835955913932250845635606162069341) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d2a8f014a72369dd
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (6873984017318211816777656061825638295685178449238593118949752817048226916073302806862863708835252483421887220365619994835955913932250845635606162069341 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7538474764778537197022496209775157004958380108163020211536446069482511707086986770541570252203602528718304674527642919854216494433493894569904558209386435662204994007 : Int) * 100000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G021082P06AtanShifted.hi) = N3.frac (7538474764778537197022496209775157004958380108163020211536446069482511707086986770541570252203602528718304674527642919854216494433493894569904558209386435662204994007) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (6873984017085390836462182564760701873419171839542122427871849200513477270035991871777186380823733604257863911486365961263799522285118232485780934207651 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7538474764782977904831857102480703885120769534151123599194209818444333404352852354656386768021174463478652078360533910135714613172535186646788612282544026874346372649 : Int) * 200000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G021082P06AtanShifted.lo) = N3.frac (7538474764782977904831857102480703885120769534151123599194209818444333404352852354656386768021174463478652078360533910135714613172535186646788612282544026874346372649) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G021082P06AtanPositive.lo = N3.frac (7538474764778537197022496209775157004958380108163020211536446069482511707086986770541570252203602528718304674527642919854216494433493894569904558209386435662204994007) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3b567d373c5b22e1
  have hBridge46 : q11EdgeS000G021082P06AtanPositive.hi = N3.frac (7538474764782977904831857102480703885120769534151123599194209818444333404352852354656386768021174463478652078360533910135714613172535186646788612282544026874346372649) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_540eb71692550651
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (7538474764778537197022496209775157004958380108163020211536446069482511707086986770541570252203602528718304674527642919854216494433493894569904558209386435662204994007 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7538474764778537197022496209775157004958380108163020211536446069482511707086986770541570252203602528718304674527642919854216494433493894569904558209386435662204994007 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G021082P06AtanShifted.hi) = q11EdgeS000G021082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (7538474764782977904831857102480703885120769534151123599194209818444333404352852354656386768021174463478652078360533910135714613172535186646788612282544026874346372649 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7538474764782977904831857102480703885120769534151123599194209818444333404352852354656386768021174463478652078360533910135714613172535186646788612282544026874346372649 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G021082P06AtanShifted.lo) = q11EdgeS000G021082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G021082P06AtanValue_exact : atanI q11EdgeS000G021082P06AtanArgument = q11EdgeS000G021082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G021082P06AtanArgument q11EdgeS000G021082P06AtanMagnitude q11EdgeS000G021082P06AtanPositive q11EdgeS000G021082P06AtanValue
    q11EdgeS000G021082P06AtanMagnitude_exact q11EdgeS000G021082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082P06AtanArgument = N3.frac (439402240522510383441) (11801935787500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11801935787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11801935787499999999 rfl
  have hInt7 : (0 : Int) * 11801935787500000000 ≤ (439402240522510383441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 439402240522510383441 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G021082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G021082P06AtanPositive.lo = N3.frac (7538474764778537197022496209775157004958380108163020211536446069482511707086986770541570252203602528718304674527642919854216494433493894569904558209386435662204994007) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3b567d373c5b22e1
  have hBridge10 : q11EdgeS000G021082P06AtanPositive.hi = N3.frac (7538474764782977904831857102480703885120769534151123599194209818444333404352852354656386768021174463478652078360533910135714613172535186646788612282544026874346372649) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_540eb71692550651
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1697584064224 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) ≤ (7538474764778537197022496209775157004958380108163020211536446069482511707086986770541570252203602528718304674527642919854216494433493894569904558209386435662204994007 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3802748984502974330523524096421023881031235180023329262846134890845523709258314369592505390168133397098095049535351586706636455147641680873642955565709442032894738432 rfl
  have hInt13 : (7538474764778537197022496209775157004958380108163020211536446069482511707086986770541570252203602528718304674527642919854216494433493894569904558209386435662204994007 : Int) * 1099511627776 < ((1697584064224 : Int)+1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1079860857475632268871755320802350294053681602488602177794515291318534275989475295626910874154609514044071759921723459415775144313245152863226522834290557967105261567 rfl
  have hBridge14 : (rdn q11EdgeS000G021082P06AtanPositive.lo) = N3.frac (1697584064224) 1099511627776 := root129_rdn_cert (1697584064224 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1697584064226 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (7538474764782977904831857102480703885120769534151123599194209818444333404352852354656386768021174463478652078360533910135714613172535186646788612282544026874346372649 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3802749014472357960040579550824850687736151372079165447262289147748422755709480090520458578168640933513522452452869531229244468819792883132279578998469607343075098623 rfl
  have hInt17 : (7538474764782977904831857102480703885120769534151123599194209818444333404352852354656386768021174463478652078360533910135714613172535186646788612282544026874346372649 : Int) * 1099511627776 ≤ (1697584064226 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1079860827506248639354699866398523487348765410432765993378361034415635229538309574698957686154101977628644357004205514893167130641093950604589899401530392656924901376 rfl
  have hBridge18 : (rup q11EdgeS000G021082P06AtanPositive.hi) = N3.frac (1697584064226) 1099511627776 := root129_rup_cert (1697584064226 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G021082P06AtanValue.lo = N3.frac (53049502007) (34359738368) := rfl
  have hBridge20 : q11EdgeS000G021082P06AtanValue.hi = N3.frac (848792032113) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1697584064224 : Int) * 34359738368 = (53049502007 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G021082P06AtanPositive.lo) = q11EdgeS000G021082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1697584064226 : Int) * 549755813888 = (848792032113 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G021082P06AtanPositive.hi) = q11EdgeS000G021082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G021082P06 : EV := ⟨⟨((-954604629265 : Rat) / 1099511627776), ((-477302314631 : Rat) / 549755813888)⟩, ⟨((374822878951 : Rat) / 1099511627776), ((46852859869 : Rat) / 137438953472)⟩, ⟨((53049502007 : Rat) / 34359738368), ((848792032113 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G021082P06AtU_exact : edge q11EdgeS000G021082P06U q11EdgeS000G021082Y = q11EdgeS000G021082P06 := by
  refine q11Edge082_exact q11EdgeS000G021082P06U q11EdgeS000G021082Y q11EdgeS000G021082P06LogArgument q11EdgeS000G021082P06AtanArgument q11EdgeS000G021082P06LogValue q11EdgeS000G021082P06AtanValue q11EdgeS000G021082P06
    q11EdgeS000G021082P06LogArgument_exact q11EdgeS000G021082P06AtanArgument_exact q11EdgeS000G021082P06LogValue_exact q11EdgeS000G021082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082P06U = N3.frac (439402240522510383441) (312584993459824045000) := rfl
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
  have hInt18 : (0 : Int) * 312584993459824045000 ≤ (439402240522510383441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 439402240522510383441 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G021082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62516998691964809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62516998691964808 rfl
  have hInt22 : (0 : Int) * 62516998691964809 ≤ (2360387157500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2360387157500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G021082P06LogValue.lo = N3.frac (374822878951) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G021082P06LogValue.hi = N3.frac (46852859869) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (374822878951 : Int) * (1099511627776 : Int) = (374822878951 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P06LogValue.lo) = N3.frac (374822878951) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (46852859869 : Int) * (137438953472 : Int) = (46852859869 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P06LogValue.hi) = N3.frac (46852859869) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G021082P06AtanValue.lo = N3.frac (53049502007) (34359738368) := rfl
  have hBridge37 : q11EdgeS000G021082P06AtanValue.hi = N3.frac (848792032113) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((374822878951 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-724688748825 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P06LogValue.lo) - (1 : Rat)) = N3.frac (-724688748825) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (13747633399094457991059786956800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (439402240522510383441 : Int) * (-724688748825 : Int) * (13747633399094457991059786956800 : Int) = (-12737194396606390560957171528273 : Int) * 312584993459824045000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G021082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P06LogValue.lo) - (1 : Rat))) = N3.frac (-12737194396606390560957171528273) (13747633399094457991059786956800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62516998691964809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (67127116206515908159471616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2360387157500000 : Int) * (53049502007 : Int) * (67127116206515908159471616 : Int) = (3913042601534164846953125 : Int) * 62516998691964809 * 34359738368 := rfl
  have hBridge52 : (q11EdgeS000G021082Y * q11EdgeS000G021082P06AtanValue.lo) = N3.frac (3913042601534164846953125) (67127116206515908159471616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (13747633399094457991059786956800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (67127116206515908159471616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (13747633399094457991059786956800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-12737194396606390560957171528273 : Int) * 67127116206515908159471616 + (3913042601534164846953125 : Int) * 13747633399094457991059786956800) * (13747633399094457991059786956800 : Int) = (-11935803271812193600301171528273 : Int) * 13747633399094457991059786956800 * 67127116206515908159471616 := rfl
  have hBridge57 : ((q11EdgeS000G021082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082P06AtanValue.lo)) = N3.frac (-11935803271812193600301171528273) (13747633399094457991059786956800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((46852859869 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-90586093603 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P06LogValue.hi) - (1 : Rat)) = N3.frac (-90586093603) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (42961354372170181222061834240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (439402240522510383441 : Int) * (-90586093603 : Int) * (42961354372170181222061834240000 : Int) = (-39803732489340045222925847227923 : Int) * 312584993459824045000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS000G021082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P06LogValue.hi) - (1 : Rat))) = N3.frac (-39803732489340045222925847227923) (42961354372170181222061834240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62516998691964809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1074033859304254530551545856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2360387157500000 : Int) * (848792032113 : Int) * (1074033859304254530551545856 : Int) = (62608681624620399649921875 : Int) * 62516998691964809 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G021082Y * q11EdgeS000G021082P06AtanValue.hi) = N3.frac (62608681624620399649921875) (1074033859304254530551545856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (42961354372170181222061834240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1074033859304254530551545856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (42961354372170181222061834240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-39803732489340045222925847227923 : Int) * 1074033859304254530551545856 + (62608681624620399649921875 : Int) * 42961354372170181222061834240000) * (42961354372170181222061834240000 : Int) = (-37299385224355229236928972227923 : Int) * 42961354372170181222061834240000 * 1074033859304254530551545856 := rfl
  have hBridge77 : ((q11EdgeS000G021082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082P06AtanValue.hi)) = N3.frac (-37299385224355229236928972227923) (42961354372170181222061834240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (13747633399094457991059786956800 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-954604629265 : Int) * 13747633399094457991059786956800 ≤ (-11935803271812193600301171528273 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9365294439353581454714734641152 rfl
  have hInt80 : (-11935803271812193600301171528273 : Int) * 1099511627776 < ((-954604629265 : Int)+1) * 13747633399094457991059786956800 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4382338959740876536345052315647 rfl
  have hBridge81 : (rdn ((q11EdgeS000G021082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082P06AtanValue.lo))) = N3.frac (-954604629265) 1099511627776 := root129_rdn_cert (-954604629265 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (42961354372170181222061834240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-954604629262 : Int)-1) * 42961354372170181222061834240000 < (-37299385224355229236928972227923 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6978911876460925518644355530751 rfl
  have hInt84 : (-37299385224355229236928972227923 : Int) * 1099511627776 ≤ (-954604629262 : Int) * 42961354372170181222061834240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35982442495709255703417478709248 rfl
  have hBridge85 : (rup ((q11EdgeS000G021082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082P06AtanValue.hi))) = N3.frac (-954604629262) 1099511627776 := root129_rup_cert (-954604629262 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G021082P06.g.lo = N3.frac (-954604629265) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-954604629265 : Int) * 1099511627776 = (-954604629265 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G021082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082P06AtanValue.lo))) = q11EdgeS000G021082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G021082P06.g.hi = N3.frac (-477302314631) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-954604629262 : Int) * 549755813888 = (-477302314631 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G021082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082P06AtanValue.hi))) = q11EdgeS000G021082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G021082P06.l.lo = N3.frac (374822878951) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (374822878951 : Int) * 1099511627776 = (374822878951 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P06LogValue.lo) = q11EdgeS000G021082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G021082P06.l.hi = N3.frac (46852859869) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (46852859869 : Int) * 137438953472 = (46852859869 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P06LogValue.hi) = q11EdgeS000G021082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G021082P06.a.lo = N3.frac (53049502007) (34359738368) := rfl
  have hInt107 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (53049502007 : Int) * 34359738368 = (53049502007 : Int) * 34359738368 := rfl
  have hBridge110 : q11EdgeS000G021082P06AtanValue.lo = q11EdgeS000G021082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G021082P06.a.hi = N3.frac (848792032113) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (848792032113 : Int) * 549755813888 = (848792032113 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G021082P06AtanValue.hi = q11EdgeS000G021082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G021082P06_exact : edge (q11EdgeS000G021082X - pinnedEdge 6) q11EdgeS000G021082Y = q11EdgeS000G021082P06 := by
  rw [q11EdgeS000G021082P06U_exact]
  exact q11EdgeS000G021082P06AtU_exact

end Li2Lean.P0.Q11Data
end
