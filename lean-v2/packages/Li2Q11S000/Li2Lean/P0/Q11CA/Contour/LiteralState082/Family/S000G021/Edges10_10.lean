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
def q11EdgeS000G021082F01U : Rat := ((1220864724172070495941 : Rat) / 312584993459824045000)
def q11EdgeS000G021082F01LogArgument : Rat := ((1490649960416078046345868676141381697475481 : Rat) / 97709378136278240986551522360162025000000)
def q11EdgeS000G021082F01AtanArgument : Rat := ((1220864724172070495941 : Rat) / 11801935787500000000)
theorem q11EdgeS000G021082F01U_exact : q11EdgeS000G021082X + frequencyEdge 1 = q11EdgeS000G021082F01U := by
  have hBridge1 : q11EdgeS000G021082X = N3.frac (751987233982334428441) (312584993459824045000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751987233982334428441 : Int) * 2 + (3 : Int) * 312584993459824045000) * (312584993459824045000 : Int) = (1220864724172070495941 : Int) * 312584993459824045000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G021082X + frequencyEdge 1) = N3.frac (1220864724172070495941) (312584993459824045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G021082F01U = N3.frac (1220864724172070495941) (312584993459824045000) := rfl
  have hInt9 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1220864724172070495941 : Int) * 312584993459824045000 = (1220864724172070495941 : Int) * 312584993459824045000 := rfl
  have hBridge12 : (q11EdgeS000G021082X + frequencyEdge 1) = q11EdgeS000G021082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G021082F01LogArgument_exact : q11EdgeS000G021082F01U ^ 2 + q11EdgeS000G021082Y ^ 2 = q11EdgeS000G021082F01LogArgument := by
  have hBridge1 : q11EdgeS000G021082F01U = N3.frac (1220864724172070495941) (312584993459824045000) := rfl
  have hInt2 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97709378136278240986551522360162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1220864724172070495941 : Int) * (1220864724172070495941 : Int) * (97709378136278240986551522360162025000000 : Int) = (1490510674727745773100712426141381697475481 : Int) * 312584993459824045000 * 312584993459824045000 := rfl
  have hBridge6 : (q11EdgeS000G021082F01U * q11EdgeS000G021082F01U) = N3.frac (1490510674727745773100712426141381697475481) (97709378136278240986551522360162025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F01U ^ 2) = (q11EdgeS000G021082F01U * q11EdgeS000G021082F01U) := pow_two q11EdgeS000G021082F01U
  have hBridge8 : (q11EdgeS000G021082F01U ^ 2) = N3.frac (1490510674727745773100712426141381697475481) (97709378136278240986551522360162025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1490510674727745773100712426141381697475481 : Int) * 3908375125451129639462060894406481 + (5571427533290929806250000000000 : Int) * 97709378136278240986551522360162025000000) * (97709378136278240986551522360162025000000 : Int) = (1490649960416078046345868676141381697475481 : Int) * 97709378136278240986551522360162025000000 * 3908375125451129639462060894406481 := rfl
  have hBridge21 : ((q11EdgeS000G021082F01U ^ 2) + (q11EdgeS000G021082Y ^ 2)) = N3.frac (1490649960416078046345868676141381697475481) (97709378136278240986551522360162025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G021082F01LogArgument = N3.frac (1490649960416078046345868676141381697475481) (97709378136278240986551522360162025000000) := rfl
  have hInt23 : (97709378136278240986551522360162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97709378136278240986551522360162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1490649960416078046345868676141381697475481 : Int) * 97709378136278240986551522360162025000000 = (1490649960416078046345868676141381697475481 : Int) * 97709378136278240986551522360162025000000 := rfl
  have hBridge26 : ((q11EdgeS000G021082F01U ^ 2) + (q11EdgeS000G021082Y ^ 2)) = q11EdgeS000G021082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G021082F01AtanArgument_exact : q11EdgeS000G021082F01U / q11EdgeS000G021082Y = q11EdgeS000G021082F01AtanArgument := by
  have hBridge1 : q11EdgeS000G021082F01U = N3.frac (1220864724172070495941) (312584993459824045000) := rfl
  have hBridge2 : q11EdgeS000G021082Y = N3.frac (2360387157500000) (62516998691964809) := rfl
  have hInt3 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62516998691964809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11801935787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2360387157500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1220864724172070495941 : Int) * 62516998691964809 * (11801935787500000000 : Int) = (1220864724172070495941 : Int) * 312584993459824045000 * (2360387157500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G021082F01U / q11EdgeS000G021082Y) = N3.frac (1220864724172070495941) (11801935787500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G021082F01AtanArgument = N3.frac (1220864724172070495941) (11801935787500000000) := rfl
  have hInt10 : (11801935787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (11801935787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1220864724172070495941 : Int) * 11801935787500000000 = (1220864724172070495941 : Int) * 11801935787500000000 := rfl
  have hBridge13 : (q11EdgeS000G021082F01U / q11EdgeS000G021082Y) = q11EdgeS000G021082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G021082F01LogK : Int := 4
def q11EdgeS000G021082F01LogDown : Rat := ((524190652065 : Rat) / 549755813888)
def q11EdgeS000G021082F01LogUp : Rat := ((1048381304131 : Rat) / 1099511627776)
def q11EdgeS000G021082F01LogY : Rat := ((-25565161823 : Rat) / 1073946465953)
theorem q11EdgeS000G021082F01LogK_exact : logRed q11EdgeS000G021082F01LogArgument = q11EdgeS000G021082F01LogK := by
  have hBridge1 : q11EdgeS000G021082F01LogArgument = N3.frac (1490649960416078046345868676141381697475481) (97709378136278240986551522360162025000000) := rfl
  have hInt2 : (97709378136278240986551522360162025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-46508363222579181554914108411300645477079 : Int) * 1490649960416078046345868676141381697475481 + (709529536663930045747471095280121746872926 : Int) * 97709378136278240986551522360162025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G021082F01LogArgument.num = (1490649960416078046345868676141381697475481 : Int) ∧ q11EdgeS000G021082F01LogArgument.den = (97709378136278240986551522360162025000000 : Nat) := N3.canonical hInt2 (-46508363222579181554914108411300645477079) (709529536663930045747471095280121746872926) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1490649960416078046345868676141381697475481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1490649960416078046345868676141381697475481 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1490649960416078046345868676141381697475481 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97709378136278240986551522360162025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97709378136278240986551522360162025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97709378136278240986551522360162025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (97709378136278240986551522360162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1563350050180451855784824357762592400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1490649960416078046345868676141381697475481 : Int) * 1 * (1563350050180451855784824357762592400000000 : Int) = (1490649960416078046345868676141381697475481 : Int) * 97709378136278240986551522360162025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS000G021082F01LogArgument / pow2z (4 : Int)) = N3.frac (1490649960416078046345868676141381697475481) (1563350050180451855784824357762592400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1563350050180451855784824357762592400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1563350050180451855784824357762592399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1490649960416078046345868676141381697475481 : Int) * 3 ≤ (4 : Int) * 1563350050180451855784824357762592400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1781450319473573284101691402626224507573557 rfl
  have hBridge42 : (q11EdgeS000G021082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1563350050180451855784824357762592400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1563350050180451855784824357762592399999999 rfl
  have hInt45 : (2 : Int) * 1563350050180451855784824357762592400000000 ≤ (1490649960416078046345868676141381697475481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1345249780887330427467957312898960292426443 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G021082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 136 = 4 := rfl
  have he : (Nat.log2 q11EdgeS000G021082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G021082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1490649960416078046345868676141381697475481 : Int) - (Nat.log2 97709378136278240986551522360162025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G021082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS000G021082F01LogDown_exact : rdn (q11EdgeS000G021082F01LogArgument / pow2z q11EdgeS000G021082F01LogK) = q11EdgeS000G021082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G021082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G021082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G021082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082F01LogArgument = N3.frac (1490649960416078046345868676141381697475481) (97709378136278240986551522360162025000000) := rfl
  have hInt10 : (97709378136278240986551522360162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1563350050180451855784824357762592400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1490649960416078046345868676141381697475481 : Int) * 1 * (1563350050180451855784824357762592400000000 : Int) = (1490649960416078046345868676141381697475481 : Int) * 97709378136278240986551522360162025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082F01LogArgument / pow2z q11EdgeS000G021082F01LogK) = N3.frac (1490649960416078046345868676141381697475481) (1563350050180451855784824357762592400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1563350050180451855784824357762592400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1048381304130 : Int) * 1563350050180451855784824357762592400000000 ≤ (1490649960416078046345868676141381697475481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1428880579231191942804455663373492158560256 rfl
  have hInt18 : (1490649960416078046345868676141381697475481 : Int) * 1099511627776 < ((1048381304130 : Int)+1) * 1563350050180451855784824357762592400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 134469470949259912980368694389100241439743 rfl
  have hBridge19 : (rdn (q11EdgeS000G021082F01LogArgument / pow2z q11EdgeS000G021082F01LogK)) = N3.frac (1048381304130) 1099511627776 := root129_rdn_cert (1048381304130 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G021082F01LogDown = N3.frac (524190652065) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1048381304130 : Int) * 549755813888 = (524190652065 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G021082F01LogArgument / pow2z q11EdgeS000G021082F01LogK)) = q11EdgeS000G021082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G021082F01LogUp_exact : rup (q11EdgeS000G021082F01LogArgument / pow2z q11EdgeS000G021082F01LogK) = q11EdgeS000G021082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G021082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G021082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G021082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082F01LogArgument = N3.frac (1490649960416078046345868676141381697475481) (97709378136278240986551522360162025000000) := rfl
  have hInt10 : (97709378136278240986551522360162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1563350050180451855784824357762592400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1490649960416078046345868676141381697475481 : Int) * 1 * (1563350050180451855784824357762592400000000 : Int) = (1490649960416078046345868676141381697475481 : Int) * 97709378136278240986551522360162025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082F01LogArgument / pow2z q11EdgeS000G021082F01LogK) = N3.frac (1490649960416078046345868676141381697475481) (1563350050180451855784824357762592400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1563350050180451855784824357762592400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1048381304131 : Int)-1) * 1563350050180451855784824357762592400000000 < (1490649960416078046345868676141381697475481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1428880579231191942804455663373492158560255 rfl
  have hInt18 : (1490649960416078046345868676141381697475481 : Int) * 1099511627776 ≤ (1048381304131 : Int) * 1563350050180451855784824357762592400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 134469470949259912980368694389100241439744 rfl
  have hBridge19 : (rup (q11EdgeS000G021082F01LogArgument / pow2z q11EdgeS000G021082F01LogK)) = N3.frac (1048381304131) 1099511627776 := root129_rup_cert (1048381304131 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G021082F01LogUp = N3.frac (1048381304131) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1048381304131 : Int) * 1099511627776 = (1048381304131 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G021082F01LogArgument / pow2z q11EdgeS000G021082F01LogK)) = q11EdgeS000G021082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G021082F01LogY_exact : logCoordinate q11EdgeS000G021082F01LogDown = q11EdgeS000G021082F01LogY := by
  have hBridge1 : q11EdgeS000G021082F01LogDown = N3.frac (524190652065) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((524190652065 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-25565161823 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G021082F01LogDown - (1 : Rat)) = N3.frac (-25565161823) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((524190652065 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1073946465953 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G021082F01LogDown + (1 : Rat)) = N3.frac (1073946465953) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1073946465953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1073946465953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-25565161823 : Int) * 549755813888 * (1073946465953 : Int) = (-25565161823 : Int) * 549755813888 * (1073946465953 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G021082F01LogDown - (1 : Rat)) / (q11EdgeS000G021082F01LogDown + (1 : Rat))) = N3.frac (-25565161823) (1073946465953) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G021082F01LogDown = ((q11EdgeS000G021082F01LogDown - (1 : Rat)) / (q11EdgeS000G021082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G021082F01LogDown = N3.frac (-25565161823) (1073946465953) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G021082F01LogY = N3.frac (-25565161823) (1073946465953) := rfl
  have hInt23 : (1073946465953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1073946465953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-25565161823 : Int) * 1073946465953 = (-25565161823 : Int) * 1073946465953 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G021082F01LogDown = q11EdgeS000G021082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G021082F01LogH0 : Rat := ((7073129757604856513643385627296493775950886193045194790628889969690283333982772198580331794212749844335486194795545179208812 : Rat) / 7071793507235522533498271257851282141453561832440435307918615603734803869433327139321157927485587371719937857911779678819785)
def q11EdgeS000G021082F01LogH1 : Rat := ((2044517094460157199547895020168114504216129169400068299993326250785807136327069725200704918305921763 : Rat) / 6131465720876130047229327608607299699167025675871027110369376513953510627287261919125405074991241865)
def q11EdgeS000G021082F01LogH2 : Rat := ((1063664986129982931701949135281121489324936092311798109407302034789988544352 : Rat) / 5316172177229688271039423801322075607381094680997397496870393657043584134985)
def q11EdgeS000G021082F01LogH3 : Rat := ((131751991058506664952347400520984880110732243609199 : Rat) / 921857445006239359246019799161664765612360469722933)
def q11EdgeS000G021082F01LogH4 : Rat := ((12692853326553645660330260 : Rat) / 114182740161560880631622691)
def q11EdgeS000G021082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G021082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G021082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G021082F01LogP1 : Rat := ((653577499036176683329 : Rat) / 1153361011732938188198209)
def q11EdgeS000G021082F01LogP2 : Rat := ((427163547246383533425874380758686746522241 : Rat) / 1330241623385626781018787588977871234649870807681)
def q11EdgeS000G021082F01LogP3 : Rat := ((279184482888713046949690626693664150284094201850103404712420289 : Rat) / 1534248824597312632334610043671594691884875809811658729255524864947643329)
def q11EdgeS000G021082F01LogP4 : Rat := ((182468696096113337181883969666037321685054670181099297469264663519663166108307662081 : Rat) / 1769542776587627719258103205947272640452244062300440724493326555253538420573524363383955288597761)
def q11EdgeS000G021082F01LogP5 : Rat := ((119257434046889930772004063749442955593806171088128283385813196517907948270129877830482887026208678147649 : Rat) / 2040921647109818912986514071529951555975053919896229526094838558076422473140931353339439517311857827336201401994741610049)
def q11EdgeS000G021082F01LogP6 : Rat := ((77943975485838108108392995166055013073132623395211927051724253320746721484190463279763153204863852262937220022670180178843521 : Rat) / 2353919455778235383796222048749966632328220328599045062514092960521566285931742639913336704587943757392949360072550950529449044424492390998202241)
theorem q11EdgeS000G021082F01LogH6_exact : hsum (q11EdgeS000G021082F01LogY ^ 2) 6 0 = q11EdgeS000G021082F01LogH6 := by
  have hBridge1 : q11EdgeS000G021082F01LogY = N3.frac (-25565161823) (1073946465953) := rfl
  have hInt2 : (1073946465953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073946465953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1153361011732938188198209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25565161823 : Int) * (-25565161823 : Int) * (1153361011732938188198209 : Int) = (653577499036176683329 : Int) * 1073946465953 * 1073946465953 := rfl
  have hBridge6 : (q11EdgeS000G021082F01LogY * q11EdgeS000G021082F01LogY) = N3.frac (653577499036176683329) (1153361011732938188198209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F01LogY ^ 2) = (q11EdgeS000G021082F01LogY * q11EdgeS000G021082F01LogY) := pow_two q11EdgeS000G021082F01LogY
  have hBridge8 : (q11EdgeS000G021082F01LogY ^ 2) = N3.frac (653577499036176683329) (1153361011732938188198209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G021082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G021082F01LogH5_exact : hsum (q11EdgeS000G021082F01LogY ^ 2) 5 1 = q11EdgeS000G021082F01LogH5 := by
  have hBridge1 : q11EdgeS000G021082F01LogY = N3.frac (-25565161823) (1073946465953) := rfl
  have hInt2 : (1073946465953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073946465953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1153361011732938188198209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25565161823 : Int) * (-25565161823 : Int) * (1153361011732938188198209 : Int) = (653577499036176683329 : Int) * 1073946465953 * 1073946465953 := rfl
  have hBridge6 : (q11EdgeS000G021082F01LogY * q11EdgeS000G021082F01LogY) = N3.frac (653577499036176683329) (1153361011732938188198209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F01LogY ^ 2) = (q11EdgeS000G021082F01LogY * q11EdgeS000G021082F01LogY) := pow_two q11EdgeS000G021082F01LogY
  have hBridge8 : (q11EdgeS000G021082F01LogY ^ 2) = N3.frac (653577499036176683329) (1153361011732938188198209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1153361011732938188198209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (653577499036176683329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1153361011732938188198209 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G021082F01LogY ^ 2) * q11EdgeS000G021082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G021082F01LogY ^ 2) * q11EdgeS000G021082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G021082F01LogY ^ 2) * q11EdgeS000G021082F01LogH6)) = q11EdgeS000G021082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082F01LogY ^ 2) 5 0 q11EdgeS000G021082F01LogH6 q11EdgeS000G021082F01LogH5 q11EdgeS000G021082F01LogH6_exact hBridge32
theorem q11EdgeS000G021082F01LogH4_exact : hsum (q11EdgeS000G021082F01LogY ^ 2) 4 2 = q11EdgeS000G021082F01LogH4 := by
  have hBridge1 : q11EdgeS000G021082F01LogY = N3.frac (-25565161823) (1073946465953) := rfl
  have hInt2 : (1073946465953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073946465953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1153361011732938188198209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25565161823 : Int) * (-25565161823 : Int) * (1153361011732938188198209 : Int) = (653577499036176683329 : Int) * 1073946465953 * 1073946465953 := rfl
  have hBridge6 : (q11EdgeS000G021082F01LogY * q11EdgeS000G021082F01LogY) = N3.frac (653577499036176683329) (1153361011732938188198209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F01LogY ^ 2) = (q11EdgeS000G021082F01LogY * q11EdgeS000G021082F01LogY) := pow_two q11EdgeS000G021082F01LogY
  have hBridge8 : (q11EdgeS000G021082F01LogY ^ 2) = N3.frac (653577499036176683329) (1153361011732938188198209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082F01LogH4 = N3.frac (12692853326553645660330260) (114182740161560880631622691) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1153361011732938188198209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12686971129062320070180299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (653577499036176683329 : Int) * (1 : Int) * (12686971129062320070180299 : Int) = (653577499036176683329 : Int) * 1153361011732938188198209 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G021082F01LogY ^ 2) * q11EdgeS000G021082F01LogH5) = N3.frac (653577499036176683329) (12686971129062320070180299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12686971129062320070180299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (114182740161560880631622691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12686971129062320070180299 + (653577499036176683329 : Int) * 9) * (114182740161560880631622691 : Int) = (12692853326553645660330260 : Int) * 9 * 12686971129062320070180299 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G021082F01LogY ^ 2) * q11EdgeS000G021082F01LogH5)) = N3.frac (12692853326553645660330260) (114182740161560880631622691) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (114182740161560880631622691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (114182740161560880631622691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12692853326553645660330260 : Int) * 114182740161560880631622691 = (12692853326553645660330260 : Int) * 114182740161560880631622691 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G021082F01LogY ^ 2) * q11EdgeS000G021082F01LogH5)) = q11EdgeS000G021082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082F01LogY ^ 2) 4 1 q11EdgeS000G021082F01LogH5 q11EdgeS000G021082F01LogH4 q11EdgeS000G021082F01LogH5_exact hBridge32
theorem q11EdgeS000G021082F01LogH3_exact : hsum (q11EdgeS000G021082F01LogY ^ 2) 3 3 = q11EdgeS000G021082F01LogH3 := by
  have hBridge1 : q11EdgeS000G021082F01LogY = N3.frac (-25565161823) (1073946465953) := rfl
  have hInt2 : (1073946465953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073946465953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1153361011732938188198209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25565161823 : Int) * (-25565161823 : Int) * (1153361011732938188198209 : Int) = (653577499036176683329 : Int) * 1073946465953 * 1073946465953 := rfl
  have hBridge6 : (q11EdgeS000G021082F01LogY * q11EdgeS000G021082F01LogY) = N3.frac (653577499036176683329) (1153361011732938188198209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F01LogY ^ 2) = (q11EdgeS000G021082F01LogY * q11EdgeS000G021082F01LogY) := pow_two q11EdgeS000G021082F01LogY
  have hBridge8 : (q11EdgeS000G021082F01LogY ^ 2) = N3.frac (653577499036176683329) (1153361011732938188198209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082F01LogH3 = N3.frac (131751991058506664952347400520984880110732243609199) (921857445006239359246019799161664765612360469722933) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082F01LogH4 = N3.frac (12692853326553645660330260) (114182740161560880631622691) := rfl
  have hInt19 : (1153361011732938188198209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (114182740161560880631622691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (131693920715177051320859971308809252230337209960419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (653577499036176683329 : Int) * (12692853326553645660330260 : Int) * (131693920715177051320859971308809252230337209960419 : Int) = (8295763332801947355347030310803982913576235540 : Int) * 1153361011732938188198209 * 114182740161560880631622691 := rfl
  have hBridge23 : ((q11EdgeS000G021082F01LogY ^ 2) * q11EdgeS000G021082F01LogH4) = N3.frac (8295763332801947355347030310803982913576235540) (131693920715177051320859971308809252230337209960419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (131693920715177051320859971308809252230337209960419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (921857445006239359246019799161664765612360469722933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 131693920715177051320859971308809252230337209960419 + (8295763332801947355347030310803982913576235540 : Int) * 7) * (921857445006239359246019799161664765612360469722933 : Int) = (131751991058506664952347400520984880110732243609199 : Int) * 7 * 131693920715177051320859971308809252230337209960419 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G021082F01LogY ^ 2) * q11EdgeS000G021082F01LogH4)) = N3.frac (131751991058506664952347400520984880110732243609199) (921857445006239359246019799161664765612360469722933) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (921857445006239359246019799161664765612360469722933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (921857445006239359246019799161664765612360469722933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (131751991058506664952347400520984880110732243609199 : Int) * 921857445006239359246019799161664765612360469722933 = (131751991058506664952347400520984880110732243609199 : Int) * 921857445006239359246019799161664765612360469722933 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G021082F01LogY ^ 2) * q11EdgeS000G021082F01LogH4)) = q11EdgeS000G021082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082F01LogY ^ 2) 3 2 q11EdgeS000G021082F01LogH4 q11EdgeS000G021082F01LogH3 q11EdgeS000G021082F01LogH4_exact hBridge32
theorem q11EdgeS000G021082F01LogH2_exact : hsum (q11EdgeS000G021082F01LogY ^ 2) 2 4 = q11EdgeS000G021082F01LogH2 := by
  have hBridge1 : q11EdgeS000G021082F01LogY = N3.frac (-25565161823) (1073946465953) := rfl
  have hInt2 : (1073946465953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073946465953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1153361011732938188198209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25565161823 : Int) * (-25565161823 : Int) * (1153361011732938188198209 : Int) = (653577499036176683329 : Int) * 1073946465953 * 1073946465953 := rfl
  have hBridge6 : (q11EdgeS000G021082F01LogY * q11EdgeS000G021082F01LogY) = N3.frac (653577499036176683329) (1153361011732938188198209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F01LogY ^ 2) = (q11EdgeS000G021082F01LogY * q11EdgeS000G021082F01LogY) := pow_two q11EdgeS000G021082F01LogY
  have hBridge8 : (q11EdgeS000G021082F01LogY ^ 2) = N3.frac (653577499036176683329) (1153361011732938188198209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082F01LogH2 = N3.frac (1063664986129982931701949135281121489324936092311798109407302034789988544352) (5316172177229688271039423801322075607381094680997397496870393657043584134985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082F01LogH3 = N3.frac (131751991058506664952347400520984880110732243609199) (921857445006239359246019799161664765612360469722933) := rfl
  have hInt19 : (1153361011732938188198209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (921857445006239359246019799161664765612360469722933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1063234435445937654207884760264415121476218936199479499374078731408716826997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (653577499036176683329 : Int) * (131751991058506664952347400520984880110732243609199 : Int) * (1063234435445937654207884760264415121476218936199479499374078731408716826997 : Int) = (86110136809055498812875003341273569743431222463722006644660676254343471 : Int) * 1153361011732938188198209 * 921857445006239359246019799161664765612360469722933 := rfl
  have hBridge23 : ((q11EdgeS000G021082F01LogY ^ 2) * q11EdgeS000G021082F01LogH3) = N3.frac (86110136809055498812875003341273569743431222463722006644660676254343471) (1063234435445937654207884760264415121476218936199479499374078731408716826997) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1063234435445937654207884760264415121476218936199479499374078731408716826997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5316172177229688271039423801322075607381094680997397496870393657043584134985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1063234435445937654207884760264415121476218936199479499374078731408716826997 + (86110136809055498812875003341273569743431222463722006644660676254343471 : Int) * 5) * (5316172177229688271039423801322075607381094680997397496870393657043584134985 : Int) = (1063664986129982931701949135281121489324936092311798109407302034789988544352 : Int) * 5 * 1063234435445937654207884760264415121476218936199479499374078731408716826997 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G021082F01LogY ^ 2) * q11EdgeS000G021082F01LogH3)) = N3.frac (1063664986129982931701949135281121489324936092311798109407302034789988544352) (5316172177229688271039423801322075607381094680997397496870393657043584134985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5316172177229688271039423801322075607381094680997397496870393657043584134985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5316172177229688271039423801322075607381094680997397496870393657043584134985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1063664986129982931701949135281121489324936092311798109407302034789988544352 : Int) * 5316172177229688271039423801322075607381094680997397496870393657043584134985 = (1063664986129982931701949135281121489324936092311798109407302034789988544352 : Int) * 5316172177229688271039423801322075607381094680997397496870393657043584134985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G021082F01LogY ^ 2) * q11EdgeS000G021082F01LogH3)) = q11EdgeS000G021082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082F01LogY ^ 2) 2 3 q11EdgeS000G021082F01LogH3 q11EdgeS000G021082F01LogH2 q11EdgeS000G021082F01LogH3_exact hBridge32
theorem q11EdgeS000G021082F01LogH1_exact : hsum (q11EdgeS000G021082F01LogY ^ 2) 1 5 = q11EdgeS000G021082F01LogH1 := by
  have hBridge1 : q11EdgeS000G021082F01LogY = N3.frac (-25565161823) (1073946465953) := rfl
  have hInt2 : (1073946465953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073946465953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1153361011732938188198209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25565161823 : Int) * (-25565161823 : Int) * (1153361011732938188198209 : Int) = (653577499036176683329 : Int) * 1073946465953 * 1073946465953 := rfl
  have hBridge6 : (q11EdgeS000G021082F01LogY * q11EdgeS000G021082F01LogY) = N3.frac (653577499036176683329) (1153361011732938188198209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F01LogY ^ 2) = (q11EdgeS000G021082F01LogY * q11EdgeS000G021082F01LogY) := pow_two q11EdgeS000G021082F01LogY
  have hBridge8 : (q11EdgeS000G021082F01LogY ^ 2) = N3.frac (653577499036176683329) (1153361011732938188198209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082F01LogH1 = N3.frac (2044517094460157199547895020168114504216129169400068299993326250785807136327069725200704918305921763) (6131465720876130047229327608607299699167025675871027110369376513953510627287261919125405074991241865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082F01LogH2 = N3.frac (1063664986129982931701949135281121489324936092311798109407302034789988544352) (5316172177229688271039423801322075607381094680997397496870393657043584134985) := rfl
  have hInt19 : (1153361011732938188198209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5316172177229688271039423801322075607381094680997397496870393657043584134985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6131465720876130047229327608607299699167025675871027110369376513953510627287261919125405074991241865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (653577499036176683329 : Int) * (1063664986129982931701949135281121489324936092311798109407302034789988544352 : Int) * (6131465720876130047229327608607299699167025675871027110369376513953510627287261919125405074991241865 : Int) = (695187501447183804785817299014604493787277443059263203534079467970260564649085492236559975507808 : Int) * 1153361011732938188198209 * 5316172177229688271039423801322075607381094680997397496870393657043584134985 := rfl
  have hBridge23 : ((q11EdgeS000G021082F01LogY ^ 2) * q11EdgeS000G021082F01LogH2) = N3.frac (695187501447183804785817299014604493787277443059263203534079467970260564649085492236559975507808) (6131465720876130047229327608607299699167025675871027110369376513953510627287261919125405074991241865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6131465720876130047229327608607299699167025675871027110369376513953510627287261919125405074991241865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6131465720876130047229327608607299699167025675871027110369376513953510627287261919125405074991241865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6131465720876130047229327608607299699167025675871027110369376513953510627287261919125405074991241865 + (695187501447183804785817299014604493787277443059263203534079467970260564649085492236559975507808 : Int) * 3) * (6131465720876130047229327608607299699167025675871027110369376513953510627287261919125405074991241865 : Int) = (2044517094460157199547895020168114504216129169400068299993326250785807136327069725200704918305921763 : Int) * 3 * 6131465720876130047229327608607299699167025675871027110369376513953510627287261919125405074991241865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G021082F01LogY ^ 2) * q11EdgeS000G021082F01LogH2)) = N3.frac (2044517094460157199547895020168114504216129169400068299993326250785807136327069725200704918305921763) (6131465720876130047229327608607299699167025675871027110369376513953510627287261919125405074991241865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6131465720876130047229327608607299699167025675871027110369376513953510627287261919125405074991241865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6131465720876130047229327608607299699167025675871027110369376513953510627287261919125405074991241865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2044517094460157199547895020168114504216129169400068299993326250785807136327069725200704918305921763 : Int) * 6131465720876130047229327608607299699167025675871027110369376513953510627287261919125405074991241865 = (2044517094460157199547895020168114504216129169400068299993326250785807136327069725200704918305921763 : Int) * 6131465720876130047229327608607299699167025675871027110369376513953510627287261919125405074991241865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G021082F01LogY ^ 2) * q11EdgeS000G021082F01LogH2)) = q11EdgeS000G021082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082F01LogY ^ 2) 1 4 q11EdgeS000G021082F01LogH2 q11EdgeS000G021082F01LogH1 q11EdgeS000G021082F01LogH2_exact hBridge32
theorem q11EdgeS000G021082F01LogH0_exact : hsum (q11EdgeS000G021082F01LogY ^ 2) 0 6 = q11EdgeS000G021082F01LogH0 := by
  have hBridge1 : q11EdgeS000G021082F01LogY = N3.frac (-25565161823) (1073946465953) := rfl
  have hInt2 : (1073946465953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073946465953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1153361011732938188198209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25565161823 : Int) * (-25565161823 : Int) * (1153361011732938188198209 : Int) = (653577499036176683329 : Int) * 1073946465953 * 1073946465953 := rfl
  have hBridge6 : (q11EdgeS000G021082F01LogY * q11EdgeS000G021082F01LogY) = N3.frac (653577499036176683329) (1153361011732938188198209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F01LogY ^ 2) = (q11EdgeS000G021082F01LogY * q11EdgeS000G021082F01LogY) := pow_two q11EdgeS000G021082F01LogY
  have hBridge8 : (q11EdgeS000G021082F01LogY ^ 2) = N3.frac (653577499036176683329) (1153361011732938188198209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082F01LogH0 = N3.frac (7073129757604856513643385627296493775950886193045194790628889969690283333982772198580331794212749844335486194795545179208812) (7071793507235522533498271257851282141453561832440435307918615603734803869433327139321157927485587371719937857911779678819785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082F01LogH1 = N3.frac (2044517094460157199547895020168114504216129169400068299993326250785807136327069725200704918305921763) (6131465720876130047229327608607299699167025675871027110369376513953510627287261919125405074991241865) := rfl
  have hInt19 : (1153361011732938188198209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6131465720876130047229327608607299699167025675871027110369376513953510627287261919125405074991241865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7071793507235522533498271257851282141453561832440435307918615603734803869433327139321157927485587371719937857911779678819785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (653577499036176683329 : Int) * (2044517094460157199547895020168114504216129169400068299993326250785807136327069725200704918305921763 : Int) * (7071793507235522533498271257851282141453561832440435307918615603734803869433327139321157927485587371719937857911779678819785 : Int) = (1336250369333980145114369445211634497324360604759482710274365955479464549445059259173866727162472615548336883765500389027 : Int) * 1153361011732938188198209 * 6131465720876130047229327608607299699167025675871027110369376513953510627287261919125405074991241865 := rfl
  have hBridge23 : ((q11EdgeS000G021082F01LogY ^ 2) * q11EdgeS000G021082F01LogH1) = N3.frac (1336250369333980145114369445211634497324360604759482710274365955479464549445059259173866727162472615548336883765500389027) (7071793507235522533498271257851282141453561832440435307918615603734803869433327139321157927485587371719937857911779678819785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7071793507235522533498271257851282141453561832440435307918615603734803869433327139321157927485587371719937857911779678819785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7071793507235522533498271257851282141453561832440435307918615603734803869433327139321157927485587371719937857911779678819785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7071793507235522533498271257851282141453561832440435307918615603734803869433327139321157927485587371719937857911779678819785 + (1336250369333980145114369445211634497324360604759482710274365955479464549445059259173866727162472615548336883765500389027 : Int) * 1) * (7071793507235522533498271257851282141453561832440435307918615603734803869433327139321157927485587371719937857911779678819785 : Int) = (7073129757604856513643385627296493775950886193045194790628889969690283333982772198580331794212749844335486194795545179208812 : Int) * 1 * 7071793507235522533498271257851282141453561832440435307918615603734803869433327139321157927485587371719937857911779678819785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G021082F01LogY ^ 2) * q11EdgeS000G021082F01LogH1)) = N3.frac (7073129757604856513643385627296493775950886193045194790628889969690283333982772198580331794212749844335486194795545179208812) (7071793507235522533498271257851282141453561832440435307918615603734803869433327139321157927485587371719937857911779678819785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7071793507235522533498271257851282141453561832440435307918615603734803869433327139321157927485587371719937857911779678819785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7071793507235522533498271257851282141453561832440435307918615603734803869433327139321157927485587371719937857911779678819785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7073129757604856513643385627296493775950886193045194790628889969690283333982772198580331794212749844335486194795545179208812 : Int) * 7071793507235522533498271257851282141453561832440435307918615603734803869433327139321157927485587371719937857911779678819785 = (7073129757604856513643385627296493775950886193045194790628889969690283333982772198580331794212749844335486194795545179208812 : Int) * 7071793507235522533498271257851282141453561832440435307918615603734803869433327139321157927485587371719937857911779678819785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G021082F01LogY ^ 2) * q11EdgeS000G021082F01LogH1)) = q11EdgeS000G021082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082F01LogY ^ 2) 0 5 q11EdgeS000G021082F01LogH1 q11EdgeS000G021082F01LogH0 q11EdgeS000G021082F01LogH1_exact hBridge32
theorem q11EdgeS000G021082F01LogP0_exact : (q11EdgeS000G021082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G021082F01LogP0 := by
  have hBridge1 : q11EdgeS000G021082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G021082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G021082F01LogP1_exact : (q11EdgeS000G021082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G021082F01LogP1 := by
  have hBridge1 : q11EdgeS000G021082F01LogP1 = N3.frac (653577499036176683329) (1153361011732938188198209) := rfl
  have hBridge2 : q11EdgeS000G021082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G021082F01LogY = N3.frac (-25565161823) (1073946465953) := rfl
  have hInt4 : (1073946465953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073946465953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1153361011732938188198209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25565161823 : Int) * (-25565161823 : Int) * (1153361011732938188198209 : Int) = (653577499036176683329 : Int) * 1073946465953 * 1073946465953 := rfl
  have hBridge8 : (q11EdgeS000G021082F01LogY * q11EdgeS000G021082F01LogY) = N3.frac (653577499036176683329) (1153361011732938188198209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082F01LogY ^ 2) = (q11EdgeS000G021082F01LogY * q11EdgeS000G021082F01LogY) := pow_two q11EdgeS000G021082F01LogY
  have hBridge10 : (q11EdgeS000G021082F01LogY ^ 2) = N3.frac (653577499036176683329) (1153361011732938188198209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1153361011732938188198209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1153361011732938188198209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (653577499036176683329 : Int) * (1153361011732938188198209 : Int) = (653577499036176683329 : Int) * 1 * 1153361011732938188198209 := rfl
  have hBridge15 : (q11EdgeS000G021082F01LogP0 * (q11EdgeS000G021082F01LogY ^ 2)) = N3.frac (653577499036176683329) (1153361011732938188198209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1153361011732938188198209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1153361011732938188198209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (653577499036176683329 : Int) * 1153361011732938188198209 = (653577499036176683329 : Int) * 1153361011732938188198209 := rfl
  have hBridge19 : (q11EdgeS000G021082F01LogP0 * (q11EdgeS000G021082F01LogY ^ 2)) = q11EdgeS000G021082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082F01LogY ^ 2) 0 q11EdgeS000G021082F01LogP0 q11EdgeS000G021082F01LogP1 q11EdgeS000G021082F01LogP0_exact hBridge19
theorem q11EdgeS000G021082F01LogP2_exact : (q11EdgeS000G021082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G021082F01LogP2 := by
  have hBridge1 : q11EdgeS000G021082F01LogP2 = N3.frac (427163547246383533425874380758686746522241) (1330241623385626781018787588977871234649870807681) := rfl
  have hBridge2 : q11EdgeS000G021082F01LogP1 = N3.frac (653577499036176683329) (1153361011732938188198209) := rfl
  have hBridge3 : q11EdgeS000G021082F01LogY = N3.frac (-25565161823) (1073946465953) := rfl
  have hInt4 : (1073946465953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073946465953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1153361011732938188198209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25565161823 : Int) * (-25565161823 : Int) * (1153361011732938188198209 : Int) = (653577499036176683329 : Int) * 1073946465953 * 1073946465953 := rfl
  have hBridge8 : (q11EdgeS000G021082F01LogY * q11EdgeS000G021082F01LogY) = N3.frac (653577499036176683329) (1153361011732938188198209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082F01LogY ^ 2) = (q11EdgeS000G021082F01LogY * q11EdgeS000G021082F01LogY) := pow_two q11EdgeS000G021082F01LogY
  have hBridge10 : (q11EdgeS000G021082F01LogY ^ 2) = N3.frac (653577499036176683329) (1153361011732938188198209) := hBridge9.trans hBridge8
  have hInt11 : (1153361011732938188198209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1153361011732938188198209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1330241623385626781018787588977871234649870807681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (653577499036176683329 : Int) * (653577499036176683329 : Int) * (1330241623385626781018787588977871234649870807681 : Int) = (427163547246383533425874380758686746522241 : Int) * 1153361011732938188198209 * 1153361011732938188198209 := rfl
  have hBridge15 : (q11EdgeS000G021082F01LogP1 * (q11EdgeS000G021082F01LogY ^ 2)) = N3.frac (427163547246383533425874380758686746522241) (1330241623385626781018787588977871234649870807681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1330241623385626781018787588977871234649870807681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1330241623385626781018787588977871234649870807681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (427163547246383533425874380758686746522241 : Int) * 1330241623385626781018787588977871234649870807681 = (427163547246383533425874380758686746522241 : Int) * 1330241623385626781018787588977871234649870807681 := rfl
  have hBridge19 : (q11EdgeS000G021082F01LogP1 * (q11EdgeS000G021082F01LogY ^ 2)) = q11EdgeS000G021082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082F01LogY ^ 2) 1 q11EdgeS000G021082F01LogP1 q11EdgeS000G021082F01LogP2 q11EdgeS000G021082F01LogP1_exact hBridge19
theorem q11EdgeS000G021082F01LogP3_exact : (q11EdgeS000G021082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G021082F01LogP3 := by
  have hBridge1 : q11EdgeS000G021082F01LogP3 = N3.frac (279184482888713046949690626693664150284094201850103404712420289) (1534248824597312632334610043671594691884875809811658729255524864947643329) := rfl
  have hBridge2 : q11EdgeS000G021082F01LogP2 = N3.frac (427163547246383533425874380758686746522241) (1330241623385626781018787588977871234649870807681) := rfl
  have hBridge3 : q11EdgeS000G021082F01LogY = N3.frac (-25565161823) (1073946465953) := rfl
  have hInt4 : (1073946465953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073946465953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1153361011732938188198209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25565161823 : Int) * (-25565161823 : Int) * (1153361011732938188198209 : Int) = (653577499036176683329 : Int) * 1073946465953 * 1073946465953 := rfl
  have hBridge8 : (q11EdgeS000G021082F01LogY * q11EdgeS000G021082F01LogY) = N3.frac (653577499036176683329) (1153361011732938188198209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082F01LogY ^ 2) = (q11EdgeS000G021082F01LogY * q11EdgeS000G021082F01LogY) := pow_two q11EdgeS000G021082F01LogY
  have hBridge10 : (q11EdgeS000G021082F01LogY ^ 2) = N3.frac (653577499036176683329) (1153361011732938188198209) := hBridge9.trans hBridge8
  have hInt11 : (1330241623385626781018787588977871234649870807681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1153361011732938188198209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1534248824597312632334610043671594691884875809811658729255524864947643329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (427163547246383533425874380758686746522241 : Int) * (653577499036176683329 : Int) * (1534248824597312632334610043671594691884875809811658729255524864947643329 : Int) = (279184482888713046949690626693664150284094201850103404712420289 : Int) * 1330241623385626781018787588977871234649870807681 * 1153361011732938188198209 := rfl
  have hBridge15 : (q11EdgeS000G021082F01LogP2 * (q11EdgeS000G021082F01LogY ^ 2)) = N3.frac (279184482888713046949690626693664150284094201850103404712420289) (1534248824597312632334610043671594691884875809811658729255524864947643329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1534248824597312632334610043671594691884875809811658729255524864947643329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1534248824597312632334610043671594691884875809811658729255524864947643329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (279184482888713046949690626693664150284094201850103404712420289 : Int) * 1534248824597312632334610043671594691884875809811658729255524864947643329 = (279184482888713046949690626693664150284094201850103404712420289 : Int) * 1534248824597312632334610043671594691884875809811658729255524864947643329 := rfl
  have hBridge19 : (q11EdgeS000G021082F01LogP2 * (q11EdgeS000G021082F01LogY ^ 2)) = q11EdgeS000G021082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082F01LogY ^ 2) 2 q11EdgeS000G021082F01LogP2 q11EdgeS000G021082F01LogP3 q11EdgeS000G021082F01LogP2_exact hBridge19
theorem q11EdgeS000G021082F01LogP4_exact : (q11EdgeS000G021082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G021082F01LogP4 := by
  have hBridge1 : q11EdgeS000G021082F01LogP4 = N3.frac (182468696096113337181883969666037321685054670181099297469264663519663166108307662081) (1769542776587627719258103205947272640452244062300440724493326555253538420573524363383955288597761) := rfl
  have hBridge2 : q11EdgeS000G021082F01LogP3 = N3.frac (279184482888713046949690626693664150284094201850103404712420289) (1534248824597312632334610043671594691884875809811658729255524864947643329) := rfl
  have hBridge3 : q11EdgeS000G021082F01LogY = N3.frac (-25565161823) (1073946465953) := rfl
  have hInt4 : (1073946465953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073946465953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1153361011732938188198209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25565161823 : Int) * (-25565161823 : Int) * (1153361011732938188198209 : Int) = (653577499036176683329 : Int) * 1073946465953 * 1073946465953 := rfl
  have hBridge8 : (q11EdgeS000G021082F01LogY * q11EdgeS000G021082F01LogY) = N3.frac (653577499036176683329) (1153361011732938188198209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082F01LogY ^ 2) = (q11EdgeS000G021082F01LogY * q11EdgeS000G021082F01LogY) := pow_two q11EdgeS000G021082F01LogY
  have hBridge10 : (q11EdgeS000G021082F01LogY ^ 2) = N3.frac (653577499036176683329) (1153361011732938188198209) := hBridge9.trans hBridge8
  have hInt11 : (1534248824597312632334610043671594691884875809811658729255524864947643329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1153361011732938188198209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1769542776587627719258103205947272640452244062300440724493326555253538420573524363383955288597761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (279184482888713046949690626693664150284094201850103404712420289 : Int) * (653577499036176683329 : Int) * (1769542776587627719258103205947272640452244062300440724493326555253538420573524363383955288597761 : Int) = (182468696096113337181883969666037321685054670181099297469264663519663166108307662081 : Int) * 1534248824597312632334610043671594691884875809811658729255524864947643329 * 1153361011732938188198209 := rfl
  have hBridge15 : (q11EdgeS000G021082F01LogP3 * (q11EdgeS000G021082F01LogY ^ 2)) = N3.frac (182468696096113337181883969666037321685054670181099297469264663519663166108307662081) (1769542776587627719258103205947272640452244062300440724493326555253538420573524363383955288597761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1769542776587627719258103205947272640452244062300440724493326555253538420573524363383955288597761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1769542776587627719258103205947272640452244062300440724493326555253538420573524363383955288597761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (182468696096113337181883969666037321685054670181099297469264663519663166108307662081 : Int) * 1769542776587627719258103205947272640452244062300440724493326555253538420573524363383955288597761 = (182468696096113337181883969666037321685054670181099297469264663519663166108307662081 : Int) * 1769542776587627719258103205947272640452244062300440724493326555253538420573524363383955288597761 := rfl
  have hBridge19 : (q11EdgeS000G021082F01LogP3 * (q11EdgeS000G021082F01LogY ^ 2)) = q11EdgeS000G021082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082F01LogY ^ 2) 3 q11EdgeS000G021082F01LogP3 q11EdgeS000G021082F01LogP4 q11EdgeS000G021082F01LogP3_exact hBridge19
theorem q11EdgeS000G021082F01LogP5_exact : (q11EdgeS000G021082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G021082F01LogP5 := by
  have hBridge1 : q11EdgeS000G021082F01LogP5 = N3.frac (119257434046889930772004063749442955593806171088128283385813196517907948270129877830482887026208678147649) (2040921647109818912986514071529951555975053919896229526094838558076422473140931353339439517311857827336201401994741610049) := rfl
  have hBridge2 : q11EdgeS000G021082F01LogP4 = N3.frac (182468696096113337181883969666037321685054670181099297469264663519663166108307662081) (1769542776587627719258103205947272640452244062300440724493326555253538420573524363383955288597761) := rfl
  have hBridge3 : q11EdgeS000G021082F01LogY = N3.frac (-25565161823) (1073946465953) := rfl
  have hInt4 : (1073946465953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073946465953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1153361011732938188198209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25565161823 : Int) * (-25565161823 : Int) * (1153361011732938188198209 : Int) = (653577499036176683329 : Int) * 1073946465953 * 1073946465953 := rfl
  have hBridge8 : (q11EdgeS000G021082F01LogY * q11EdgeS000G021082F01LogY) = N3.frac (653577499036176683329) (1153361011732938188198209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082F01LogY ^ 2) = (q11EdgeS000G021082F01LogY * q11EdgeS000G021082F01LogY) := pow_two q11EdgeS000G021082F01LogY
  have hBridge10 : (q11EdgeS000G021082F01LogY ^ 2) = N3.frac (653577499036176683329) (1153361011732938188198209) := hBridge9.trans hBridge8
  have hInt11 : (1769542776587627719258103205947272640452244062300440724493326555253538420573524363383955288597761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1153361011732938188198209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2040921647109818912986514071529951555975053919896229526094838558076422473140931353339439517311857827336201401994741610049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (182468696096113337181883969666037321685054670181099297469264663519663166108307662081 : Int) * (653577499036176683329 : Int) * (2040921647109818912986514071529951555975053919896229526094838558076422473140931353339439517311857827336201401994741610049 : Int) = (119257434046889930772004063749442955593806171088128283385813196517907948270129877830482887026208678147649 : Int) * 1769542776587627719258103205947272640452244062300440724493326555253538420573524363383955288597761 * 1153361011732938188198209 := rfl
  have hBridge15 : (q11EdgeS000G021082F01LogP4 * (q11EdgeS000G021082F01LogY ^ 2)) = N3.frac (119257434046889930772004063749442955593806171088128283385813196517907948270129877830482887026208678147649) (2040921647109818912986514071529951555975053919896229526094838558076422473140931353339439517311857827336201401994741610049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2040921647109818912986514071529951555975053919896229526094838558076422473140931353339439517311857827336201401994741610049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2040921647109818912986514071529951555975053919896229526094838558076422473140931353339439517311857827336201401994741610049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (119257434046889930772004063749442955593806171088128283385813196517907948270129877830482887026208678147649 : Int) * 2040921647109818912986514071529951555975053919896229526094838558076422473140931353339439517311857827336201401994741610049 = (119257434046889930772004063749442955593806171088128283385813196517907948270129877830482887026208678147649 : Int) * 2040921647109818912986514071529951555975053919896229526094838558076422473140931353339439517311857827336201401994741610049 := rfl
  have hBridge19 : (q11EdgeS000G021082F01LogP4 * (q11EdgeS000G021082F01LogY ^ 2)) = q11EdgeS000G021082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082F01LogY ^ 2) 4 q11EdgeS000G021082F01LogP4 q11EdgeS000G021082F01LogP5 q11EdgeS000G021082F01LogP4_exact hBridge19
theorem q11EdgeS000G021082F01LogP6_exact : (q11EdgeS000G021082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G021082F01LogP6 := by
  have hBridge1 : q11EdgeS000G021082F01LogP6 = N3.frac (77943975485838108108392995166055013073132623395211927051724253320746721484190463279763153204863852262937220022670180178843521) (2353919455778235383796222048749966632328220328599045062514092960521566285931742639913336704587943757392949360072550950529449044424492390998202241) := rfl
  have hBridge2 : q11EdgeS000G021082F01LogP5 = N3.frac (119257434046889930772004063749442955593806171088128283385813196517907948270129877830482887026208678147649) (2040921647109818912986514071529951555975053919896229526094838558076422473140931353339439517311857827336201401994741610049) := rfl
  have hBridge3 : q11EdgeS000G021082F01LogY = N3.frac (-25565161823) (1073946465953) := rfl
  have hInt4 : (1073946465953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073946465953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1153361011732938188198209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25565161823 : Int) * (-25565161823 : Int) * (1153361011732938188198209 : Int) = (653577499036176683329 : Int) * 1073946465953 * 1073946465953 := rfl
  have hBridge8 : (q11EdgeS000G021082F01LogY * q11EdgeS000G021082F01LogY) = N3.frac (653577499036176683329) (1153361011732938188198209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082F01LogY ^ 2) = (q11EdgeS000G021082F01LogY * q11EdgeS000G021082F01LogY) := pow_two q11EdgeS000G021082F01LogY
  have hBridge10 : (q11EdgeS000G021082F01LogY ^ 2) = N3.frac (653577499036176683329) (1153361011732938188198209) := hBridge9.trans hBridge8
  have hInt11 : (2040921647109818912986514071529951555975053919896229526094838558076422473140931353339439517311857827336201401994741610049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1153361011732938188198209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2353919455778235383796222048749966632328220328599045062514092960521566285931742639913336704587943757392949360072550950529449044424492390998202241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (119257434046889930772004063749442955593806171088128283385813196517907948270129877830482887026208678147649 : Int) * (653577499036176683329 : Int) * (2353919455778235383796222048749966632328220328599045062514092960521566285931742639913336704587943757392949360072550950529449044424492390998202241 : Int) = (77943975485838108108392995166055013073132623395211927051724253320746721484190463279763153204863852262937220022670180178843521 : Int) * 2040921647109818912986514071529951555975053919896229526094838558076422473140931353339439517311857827336201401994741610049 * 1153361011732938188198209 := rfl
  have hBridge15 : (q11EdgeS000G021082F01LogP5 * (q11EdgeS000G021082F01LogY ^ 2)) = N3.frac (77943975485838108108392995166055013073132623395211927051724253320746721484190463279763153204863852262937220022670180178843521) (2353919455778235383796222048749966632328220328599045062514092960521566285931742639913336704587943757392949360072550950529449044424492390998202241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2353919455778235383796222048749966632328220328599045062514092960521566285931742639913336704587943757392949360072550950529449044424492390998202241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2353919455778235383796222048749966632328220328599045062514092960521566285931742639913336704587943757392949360072550950529449044424492390998202241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (77943975485838108108392995166055013073132623395211927051724253320746721484190463279763153204863852262937220022670180178843521 : Int) * 2353919455778235383796222048749966632328220328599045062514092960521566285931742639913336704587943757392949360072550950529449044424492390998202241 = (77943975485838108108392995166055013073132623395211927051724253320746721484190463279763153204863852262937220022670180178843521 : Int) * 2353919455778235383796222048749966632328220328599045062514092960521566285931742639913336704587943757392949360072550950529449044424492390998202241 := rfl
  have hBridge19 : (q11EdgeS000G021082F01LogP5 * (q11EdgeS000G021082F01LogY ^ 2)) = q11EdgeS000G021082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082F01LogY ^ 2) 5 q11EdgeS000G021082F01LogP5 q11EdgeS000G021082F01LogP6 q11EdgeS000G021082F01LogP5_exact hBridge19
def q11EdgeS000G021082F01LogPositive : QI := ⟨((1498068086599 : Rat) / 549755813888), ((187258510825 : Rat) / 68719476736)⟩
theorem q11EdgeS000G021082F01LogPositive_exact : logPos q11EdgeS000G021082F01LogArgument q11EdgeS000G021082F01LogK = q11EdgeS000G021082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G021082F01LogArgument q11EdgeS000G021082F01LogK q11EdgeS000G021082F01LogDown q11EdgeS000G021082F01LogUp q11EdgeS000G021082F01LogY q11EdgeS000G021082F01LogH0 q11EdgeS000G021082F01LogP6 q11EdgeS000G021082F01LogPositive
    q11EdgeS000G021082F01LogDown_exact q11EdgeS000G021082F01LogUp_exact q11EdgeS000G021082F01LogY_exact q11EdgeS000G021082F01LogH0_exact q11EdgeS000G021082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082F01LogDown = N3.frac (524190652065) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G021082F01LogUp = N3.frac (1048381304131) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G021082F01LogY = N3.frac (-25565161823) (1073946465953) := rfl
  have hBridge7 : q11EdgeS000G021082F01LogH0 = N3.frac (7073129757604856513643385627296493775950886193045194790628889969690283333982772198580331794212749844335486194795545179208812) (7071793507235522533498271257851282141453561832440435307918615603734803869433327139321157927485587371719937857911779678819785) := rfl
  have hBridge8 : q11EdgeS000G021082F01LogP6 = N3.frac (77943975485838108108392995166055013073132623395211927051724253320746721484190463279763153204863852262937220022670180178843521) (2353919455778235383796222048749966632328220328599045062514092960521566285931742639913336704587943757392949360072550950529449044424492390998202241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (524190652065 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 524190652064 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G021082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1073946465953 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1073946465952 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-25565161823 : Int) * 1 < (0 : Int) * 1073946465953 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25565161822 rfl
  have hBridge16 : q11EdgeS000G021082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G021082F01LogY) = N3.frac (25565161823) (1073946465953) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-25565161823) (1073946465953))
  have hInt18 : (1073946465953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7071793507235522533498271257851282141453561832440435307918615603734803869433327139321157927485587371719937857911779678819785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7594727645044960559673765475404340460263954572413572248316118583771274083405511322032480819702936401201032997773128846517269506725280105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-25565161823 : Int) * (7073129757604856513643385627296493775950886193045194790628889969690283333982772198580331794212749844335486194795545179208812 : Int) * (7594727645044960559673765475404340460263954572413572248316118583771274083405511322032480819702936401201032997773128846517269506725280105 : Int) = (-180825706848244921661988760875427229382696711225456821974984176013993658623989526350851673184080884660254764471330612905980813887584276 : Int) * 1073946465953 * 7071793507235522533498271257851282141453561832440435307918615603734803869433327139321157927485587371719937857911779678819785 := rfl
  have hBridge22 : (q11EdgeS000G021082F01LogY * q11EdgeS000G021082F01LogH0) = N3.frac (-180825706848244921661988760875427229382696711225456821974984176013993658623989526350851673184080884660254764471330612905980813887584276) (7594727645044960559673765475404340460263954572413572248316118583771274083405511322032480819702936401201032997773128846517269506725280105) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7594727645044960559673765475404340460263954572413572248316118583771274083405511322032480819702936401201032997773128846517269506725280105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7594727645044960559673765475404340460263954572413572248316118583771274083405511322032480819702936401201032997773128846517269506725280105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-180825706848244921661988760875427229382696711225456821974984176013993658623989526350851673184080884660254764471330612905980813887584276 : Int) * (7594727645044960559673765475404340460263954572413572248316118583771274083405511322032480819702936401201032997773128846517269506725280105 : Int) = (-361651413696489843323977521750854458765393422450913643949968352027987317247979052701703346368161769320509528942661225811961627775168552 : Int) * 1 * 7594727645044960559673765475404340460263954572413572248316118583771274083405511322032480819702936401201032997773128846517269506725280105 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G021082F01LogY * q11EdgeS000G021082F01LogH0)) = N3.frac (-361651413696489843323977521750854458765393422450913643949968352027987317247979052701703346368161769320509528942661225811961627775168552) (7594727645044960559673765475404340460263954572413572248316118583771274083405511322032480819702936401201032997773128846517269506725280105) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1073946465953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2353919455778235383796222048749966632328220328599045062514092960521566285931742639913336704587943757392949360072550950529449044424492390998202241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2527983480671044955722529270367883946115565142248876820417604092209451260416626909917646596084381359343285981969408977002632735511876502068458366698314800673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25565161823 : Int) * (77943975485838108108392995166055013073132623395211927051724253320746721484190463279763153204863852262937220022670180178843521 : Int) * (2527983480671044955722529270367883946115565142248876820417604092209451260416626909917646596084381359343285981969408977002632735511876502068458366698314800673 : Int) = (1992650346423396278571235345899853165735016050639108598457001827318735057940039929900484332795085453785154775169318884828701695360098783 : Int) * 1073946465953 * 2353919455778235383796222048749966632328220328599045062514092960521566285931742639913336704587943757392949360072550950529449044424492390998202241 := rfl
  have hBridge32 : ((-q11EdgeS000G021082F01LogY) * q11EdgeS000G021082F01LogP6) = N3.frac (1992650346423396278571235345899853165735016050639108598457001827318735057940039929900484332795085453785154775169318884828701695360098783) (2527983480671044955722529270367883946115565142248876820417604092209451260416626909917646596084381359343285981969408977002632735511876502068458366698314800673) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1073946465953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1073946465953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1153361011732938188198209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-25565161823 : Int) * (-25565161823 : Int) * (1153361011732938188198209 : Int) = (653577499036176683329 : Int) * 1073946465953 * 1073946465953 := rfl
  have hBridge37 : (q11EdgeS000G021082F01LogY * q11EdgeS000G021082F01LogY) = N3.frac (653577499036176683329) (1153361011732938188198209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G021082F01LogY ^ 2) = (q11EdgeS000G021082F01LogY * q11EdgeS000G021082F01LogY) := pow_two q11EdgeS000G021082F01LogY
  have hBridge39 : (q11EdgeS000G021082F01LogY ^ 2) = N3.frac (653577499036176683329) (1153361011732938188198209) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1153361011732938188198209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1153361011732938188198209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1153361011732938188198209 - (653577499036176683329 : Int) * 1) * (1153361011732938188198209 : Int) = (1152707434233902011514880 : Int) * 1 * 1153361011732938188198209 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G021082F01LogY ^ 2)) = N3.frac (1152707434233902011514880) (1153361011732938188198209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2527983480671044955722529270367883946115565142248876820417604092209451260416626909917646596084381359343285981969408977002632735511876502068458366698314800673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1153361011732938188198209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2526550942979815692483819309805268671289326602487736633365358867635766514073490633775149511429865512793410169208387704048249003936413170883876864277201551360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1152707434233902011514880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1992650346423396278571235345899853165735016050639108598457001827318735057940039929900484332795085453785154775169318884828701695360098783 : Int) * 1153361011732938188198209 * (2526550942979815692483819309805268671289326602487736633365358867635766514073490633775149511429865512793410169208387704048249003936413170883876864277201551360 : Int) = (1992650346423396278571235345899853165735016050639108598457001827318735057940039929900484332795085453785154775169318884828701695360098783 : Int) * 2527983480671044955722529270367883946115565142248876820417604092209451260416626909917646596084381359343285981969408977002632735511876502068458366698314800673 * (1152707434233902011514880 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G021082F01LogY) * q11EdgeS000G021082F01LogP6) / ((1 : Rat) - (q11EdgeS000G021082F01LogY ^ 2))) = N3.frac (1992650346423396278571235345899853165735016050639108598457001827318735057940039929900484332795085453785154775169318884828701695360098783) (2526550942979815692483819309805268671289326602487736633365358867635766514073490633775149511429865512793410169208387704048249003936413170883876864277201551360) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2526550942979815692483819309805268671289326602487736633365358867635766514073490633775149511429865512793410169208387704048249003936413170883876864277201551360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1263275471489907846241909654902634335644663301243868316682679433817883257036745316887574755714932756396705084604193852024124501968206585441938432138600775680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1992650346423396278571235345899853165735016050639108598457001827318735057940039929900484332795085453785154775169318884828701695360098783 : Int) * (1263275471489907846241909654902634335644663301243868316682679433817883257036745316887574755714932756396705084604193852024124501968206585441938432138600775680 : Int) = (1992650346423396278571235345899853165735016050639108598457001827318735057940039929900484332795085453785154775169318884828701695360098783 : Int) * 1 * 2526550942979815692483819309805268671289326602487736633365358867635766514073490633775149511429865512793410169208387704048249003936413170883876864277201551360 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G021082F01LogY) * q11EdgeS000G021082F01LogP6) / ((1 : Rat) - (q11EdgeS000G021082F01LogY ^ 2)))) = N3.frac (1992650346423396278571235345899853165735016050639108598457001827318735057940039929900484332795085453785154775169318884828701695360098783) (1263275471489907846241909654902634335644663301243868316682679433817883257036745316887574755714932756396705084604193852024124501968206585441938432138600775680) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS000G021082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS000G021082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G021082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G021082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1048381304131 : Int) * 549755813888 - (524190652065 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G021082F01LogUp - q11EdgeS000G021082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1048381304130 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (524190652065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1048381304130 : Int) = (1 : Int) * 1099511627776 * (524190652065 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G021082F01LogUp - q11EdgeS000G021082F01LogDown) / q11EdgeS000G021082F01LogDown) = N3.frac (1) (1048381304130) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (7594727645044960559673765475404340460263954572413572248316118583771274083405511322032480819702936401201032997773128846517269506725280105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1263275471489907846241909654902634335644663301243868316682679433817883257036745316887574755714932756396705084604193852024124501968206585441938432138600775680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (19454442260944580832125408685500568768927814839155572076913263280795402158365877880068651238009964448509258302904585321171517330310381415805851854934451945472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-361651413696489843323977521750854458765393422450913643949968352027987317247979052701703346368161769320509528942661225811961627775168552 : Int) * 1263275471489907846241909654902634335644663301243868316682679433817883257036745316887574755714932756396705084604193852024124501968206585441938432138600775680 - (1992650346423396278571235345899853165735016050639108598457001827318735057940039929900484332795085453785154775169318884828701695360098783 : Int) * 7594727645044960559673765475404340460263954572413572248316118583771274083405511322032480819702936401201032997773128846517269506725280105) * (19454442260944580832125408685500568768927814839155572076913263280795402158365877880068651238009964448509258302904585321171517330310381415805851854934451945472 : Int) = (-926396162598098344999249387889828275707521702696841516351707378082402171465401700150705470644942888045667605114973580186282417160536433117303675187738534711 : Int) * 7594727645044960559673765475404340460263954572413572248316118583771274083405511322032480819702936401201032997773128846517269506725280105 * 1263275471489907846241909654902634335644663301243868316682679433817883257036745316887574755714932756396705084604193852024124501968206585441938432138600775680 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G021082F01LogY * q11EdgeS000G021082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G021082F01LogY) * q11EdgeS000G021082F01LogP6) / ((1 : Rat) - (q11EdgeS000G021082F01LogY ^ 2))))) = N3.frac (-926396162598098344999249387889828275707521702696841516351707378082402171465401700150705470644942888045667605114973580186282417160536433117303675187738534711) (19454442260944580832125408685500568768927814839155572076913263280795402158365877880068651238009964448509258302904585321171517330310381415805851854934451945472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G021082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (19454442260944580832125408685500568768927814839155572076913263280795402158365877880068651238009964448509258302904585321171517330310381415805851854934451945472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (9276600962135591903746322958708080658401400966241632498222953453443242148573817195925069445614797806028966094448368702493437447695913989928174903361536000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-926396162598098344999249387889828275707521702696841516351707378082402171465401700150705470644942888045667605114973580186282417160536433117303675187738534711 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 19454442260944580832125408685500568768927814839155572076913263280795402158365877880068651238009964448509258302904585321171517330310381415805851854934451945472) * (9276600962135591903746322958708080658401400966241632498222953453443242148573817195925069445614797806028966094448368702493437447695913989928174903361536000000000000000000000 : Int) = (25278459094792288675612912098815151904681589650145340047378340905699011135496210577380025041615976108631859492723163860706224950842088484304298470438659798588210414544366173 : Int) * 19454442260944580832125408685500568768927814839155572076913263280795402158365877880068651238009964448509258302904585321171517330310381415805851854934451945472 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G021082F01LogY * q11EdgeS000G021082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G021082F01LogY) * q11EdgeS000G021082F01LogP6) / ((1 : Rat) - (q11EdgeS000G021082F01LogY ^ 2))))) + ((q11EdgeS000G021082F01LogK : Rat) * L2.lo)) = N3.frac (25278459094792288675612912098815151904681589650145340047378340905699011135496210577380025041615976108631859492723163860706224950842088484304298470438659798588210414544366173) (9276600962135591903746322958708080658401400966241632498222953453443242148573817195925069445614797806028966094448368702493437447695913989928174903361536000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (7594727645044960559673765475404340460263954572413572248316118583771274083405511322032480819702936401201032997773128846517269506725280105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1263275471489907846241909654902634335644663301243868316682679433817883257036745316887574755714932756396705084604193852024124501968206585441938432138600775680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (97272211304722904160627043427502843844639074195777860384566316403977010791829389400343256190049822242546291514522926605857586651551907079029259274672259727360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-361651413696489843323977521750854458765393422450913643949968352027987317247979052701703346368161769320509528942661225811961627775168552 : Int) * 1263275471489907846241909654902634335644663301243868316682679433817883257036745316887574755714932756396705084604193852024124501968206585441938432138600775680 + (1992650346423396278571235345899853165735016050639108598457001827318735057940039929900484332795085453785154775169318884828701695360098783 : Int) * 7594727645044960559673765475404340460263954572413572248316118583771274083405511322032480819702936401201032997773128846517269506725280105) * (97272211304722904160627043427502843844639074195777860384566316403977010791829389400343256190049822242546291514522926605857586651551907079029259274672259727360 : Int) = (-4631980812990491724689378786099938351637638270215630194235344418613588133164630219346442154301948291023663438324424741048498250426607057322898314853237460973 : Int) * 7594727645044960559673765475404340460263954572413572248316118583771274083405511322032480819702936401201032997773128846517269506725280105 * 1263275471489907846241909654902634335644663301243868316682679433817883257036745316887574755714932756396705084604193852024124501968206585441938432138600775680 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G021082F01LogY * q11EdgeS000G021082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G021082F01LogY) * q11EdgeS000G021082F01LogP6) / ((1 : Rat) - (q11EdgeS000G021082F01LogY ^ 2))))) = N3.frac (-4631980812990491724689378786099938351637638270215630194235344418613588133164630219346442154301948291023663438324424741048498250426607057322898314853237460973) (97272211304722904160627043427502843844639074195777860384566316403977010791829389400343256190049822242546291514522926605857586651551907079029259274672259727360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (97272211304722904160627043427502843844639074195777860384566316403977010791829389400343256190049822242546291514522926605857586651551907079029259274672259727360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1048381304130 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (32424070434907634720209014475834281281546358065259286794855438801325670263943129800114418730016607414182097171507642201952528883850635693009753091557419909120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-4631980812990491724689378786099938351637638270215630194235344418613588133164630219346442154301948291023663438324424741048498250426607057322898314853237460973 : Int) * 1048381304130 + (1 : Int) * 97272211304722904160627043427502843844639074195777860384566316403977010791829389400343256190049822242546291514522926605857586651551907079029259274672259727360) * (32424070434907634720209014475834281281546358065259286794855438801325670263943129800114418730016607414182097171507642201952528883850635693009753091557419909120 : Int) = (-1543993604299236162468612292678969739948156842400615554602398639953340356910207860580982065718510427678943092866469168524335632063732781093431285293678789967 : Int) * 97272211304722904160627043427502843844639074195777860384566316403977010791829389400343256190049822242546291514522926605857586651551907079029259274672259727360 * 1048381304130 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G021082F01LogY * q11EdgeS000G021082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G021082F01LogY) * q11EdgeS000G021082F01LogP6) / ((1 : Rat) - (q11EdgeS000G021082F01LogY ^ 2))))) + ((q11EdgeS000G021082F01LogUp - q11EdgeS000G021082F01LogDown) / q11EdgeS000G021082F01LogDown)) = N3.frac (-1543993604299236162468612292678969739948156842400615554602398639953340356910207860580982065718510427678943092866469168524335632063732781093431285293678789967) (32424070434907634720209014475834281281546358065259286794855438801325670263943129800114418730016607414182097171507642201952528883850635693009753091557419909120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G021082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (32424070434907634720209014475834281281546358065259286794855438801325670263943129800114418730016607414182097171507642201952528883850635693009753091557419909120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (3092200320711863967915440986236026886133800322080544166074317817814414049524605731975023148538265935342988698149456234164479149231971329976058301120512000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1543993604299236162468612292678969739948156842400615554602398639953340356910207860580982065718510427678943092866469168524335632063732781093431285293678789967 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 32424070434907634720209014475834281281546358065259286794855438801325670263943129800114418730016607414182097171507642201952528883850635693009753091557419909120) * (3092200320711863967915440986236026886133800322080544166074317817814414049524605731975023148538265935342988698149456234164479149231971329976058301120512000000000000000000000 : Int) = (8426153031600379058239439267346162510279645018574408631277968381331048464211635437281763095207584328830734531598170673636356852728891794646844723893825063756765692186718689 : Int) * 32424070434907634720209014475834281281546358065259286794855438801325670263943129800114418730016607414182097171507642201952528883850635693009753091557419909120 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G021082F01LogY * q11EdgeS000G021082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G021082F01LogY) * q11EdgeS000G021082F01LogP6) / ((1 : Rat) - (q11EdgeS000G021082F01LogY ^ 2))))) + ((q11EdgeS000G021082F01LogUp - q11EdgeS000G021082F01LogDown) / q11EdgeS000G021082F01LogDown)) + ((q11EdgeS000G021082F01LogK : Rat) * L2.hi)) = N3.frac (8426153031600379058239439267346162510279645018574408631277968381331048464211635437281763095207584328830734531598170673636356852728891794646844723893825063756765692186718689) (3092200320711863967915440986236026886133800322080544166074317817814414049524605731975023148538265935342988698149456234164479149231971329976058301120512000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (9276600962135591903746322958708080658401400966241632498222953453443242148573817195925069445614797806028966094448368702493437447695913989928174903361536000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2996136173198 : Int) * 9276600962135591903746322958708080658401400966241632498222953453443242148573817195925069445614797806028966094448368702493437447695913989928174903361536000000000000000000000 ≤ (25278459094792288675612912098815151904681589650145340047378340905699011135496210577380025041615976108631859492723163860706224950842088484304298470438659798588210414544366173 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6283582252504586984414477786867672013392812660008275146651861180972578596635570518108351732789268216736286343437685388186267144490368307701914598303411618471796245421621248 rfl
  have hInt115 : (25278459094792288675612912098815151904681589650145340047378340905699011135496210577380025041615976108631859492723163860706224950842088484304298470438659798588210414544366173 : Int) * 1099511627776 < ((2996136173198 : Int)+1) * 9276600962135591903746322958708080658401400966241632498222953453443242148573817195925069445614797806028966094448368702493437447695913989928174903361536000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2993018709631004919331845171840408645008588306233357351571092272470663551938246677816717712825529589292679751010683314307170303205545682226260305058124381528203754578378751 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G021082F01LogY * q11EdgeS000G021082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G021082F01LogY) * q11EdgeS000G021082F01LogP6) / ((1 : Rat) - (q11EdgeS000G021082F01LogY ^ 2))))) + ((q11EdgeS000G021082F01LogK : Rat) * L2.lo))) = N3.frac (2996136173198) 1099511627776 := root129_rdn_cert (2996136173198 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (3092200320711863967915440986236026886133800322080544166074317817814414049524605731975023148538265935342988698149456234164479149231971329976058301120512000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2996136173200 : Int)-1) * 3092200320711863967915440986236026886133800322080544166074317817814414049524605731975023148538265935342988698149456234164479149231971329976058301120512000000000000000000000 < (8426153031600379058239439267346162510279645018574408631277968381331048464211635437281763095207584328830734531598170673636356852728891794646844723893825063756765692186718689 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2245336315042699877543959737598214047002529559611892782582006088927077215850769060014859879546850026218809721480970921450304219372370821488839442630539949250430670590705663 rfl
  have hInt119 : (8426153031600379058239439267346162510279645018574408631277968381331048464211635437281763095207584328830734531598170673636356852728891794646844723893825063756765692186718689 : Int) * 1099511627776 ≤ (2996136173200 : Int) * 3092200320711863967915440986236026886133800322080544166074317817814414049524605731975023148538265935342988698149456234164479149231971329976058301120512000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 846864005669164090371481248637812839131270762468651383492311728887336833673836671960163268991415909124178976668485312714174929859600508487218858489972050749569329409294336 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G021082F01LogY * q11EdgeS000G021082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G021082F01LogY) * q11EdgeS000G021082F01LogP6) / ((1 : Rat) - (q11EdgeS000G021082F01LogY ^ 2))))) + ((q11EdgeS000G021082F01LogUp - q11EdgeS000G021082F01LogDown) / q11EdgeS000G021082F01LogDown)) + ((q11EdgeS000G021082F01LogK : Rat) * L2.hi))) = N3.frac (2996136173200) 1099511627776 := root129_rup_cert (2996136173200 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G021082F01LogPositive.lo = N3.frac (1498068086599) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G021082F01LogPositive.hi = N3.frac (187258510825) (68719476736) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2996136173198 : Int) * 549755813888 = (1498068086599 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G021082F01LogY * q11EdgeS000G021082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G021082F01LogY) * q11EdgeS000G021082F01LogP6) / ((1 : Rat) - (q11EdgeS000G021082F01LogY ^ 2))))) + ((q11EdgeS000G021082F01LogK : Rat) * L2.lo))) = q11EdgeS000G021082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2996136173200 : Int) * 68719476736 = (187258510825 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G021082F01LogY * q11EdgeS000G021082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G021082F01LogY) * q11EdgeS000G021082F01LogP6) / ((1 : Rat) - (q11EdgeS000G021082F01LogY ^ 2))))) + ((q11EdgeS000G021082F01LogUp - q11EdgeS000G021082F01LogDown) / q11EdgeS000G021082F01LogDown)) + ((q11EdgeS000G021082F01LogK : Rat) * L2.hi))) = q11EdgeS000G021082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G021082F01LogValue : QI := ⟨((1498068086599 : Rat) / 549755813888), ((187258510825 : Rat) / 68719476736)⟩
theorem q11EdgeS000G021082F01LogValue_exact : logI q11EdgeS000G021082F01LogArgument = q11EdgeS000G021082F01LogValue := by
  refine q11LogI082_exact q11EdgeS000G021082F01LogArgument q11EdgeS000G021082F01LogK q11EdgeS000G021082F01LogPositive q11EdgeS000G021082F01LogValue q11EdgeS000G021082F01LogK_exact q11EdgeS000G021082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082F01LogArgument = N3.frac (1490649960416078046345868676141381697475481) (97709378136278240986551522360162025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97709378136278240986551522360162025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97709378136278240986551522360162024999999 rfl
  have hInt7 : (0 : Int) * 97709378136278240986551522360162025000000 < (1490649960416078046345868676141381697475481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1490649960416078046345868676141381697475480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G021082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G021082F01LogPositive.lo = N3.frac (1498068086599) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G021082F01LogPositive.hi = N3.frac (187258510825) (68719476736) := rfl
  have hBridge11 : q11EdgeS000G021082F01LogValue.lo = N3.frac (1498068086599) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G021082F01LogValue.hi = N3.frac (187258510825) (68719476736) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1498068086599 : Int) * 549755813888 = (1498068086599 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G021082F01LogPositive.lo = q11EdgeS000G021082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (187258510825 : Int) * 68719476736 = (187258510825 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS000G021082F01LogPositive.hi = q11EdgeS000G021082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G021082F01AtanMagnitude : Rat := ((1220864724172070495941 : Rat) / 11801935787500000000)
def q11EdgeS000G021082F01AtanReduced : Rat := ((11801935787500000000 : Rat) / 1220864724172070495941)
def q11EdgeS000G021082F01AtanRatio : Rat := ((11801935787500000000 : Rat) / 1220864724172070495941)
def q11EdgeS000G021082F01AtanDown : Rat := ((1328603957 : Rat) / 137438953472)
def q11EdgeS000G021082F01AtanUp : Rat := ((10628831657 : Rat) / 1099511627776)
def q11EdgeS000G021082F01AtanIndex : Nat := 0
theorem q11EdgeS000G021082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G021082F01AtanArgument = q11EdgeS000G021082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G021082F01AtanArgument = N3.frac (1220864724172070495941) (11801935787500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11801935787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11801935787499999999 rfl
  have hInt5 : (0 : Int) * 11801935787500000000 ≤ (1220864724172070495941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1220864724172070495941 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G021082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G021082F01AtanMagnitude = N3.frac (1220864724172070495941) (11801935787500000000) := rfl
  have hInt8 : (11801935787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11801935787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1220864724172070495941 : Int) * 11801935787500000000 = (1220864724172070495941 : Int) * 11801935787500000000 := rfl
  have hBridge11 : q11EdgeS000G021082F01AtanArgument = q11EdgeS000G021082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G021082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G021082F01AtanMagnitude = q11EdgeS000G021082F01AtanReduced := by
  have hBridge1 : q11EdgeS000G021082F01AtanMagnitude = N3.frac (1220864724172070495941) (11801935787500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11801935787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11801935787499999999 rfl
  have hInt5 : (1 : Int) * 11801935787500000000 < (1220864724172070495941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1209062788384570495940 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G021082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (11801935787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1220864724172070495941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1220864724172070495941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 11801935787500000000 * (1220864724172070495941 : Int) = (11801935787500000000 : Int) * 1 * (1220864724172070495941 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G021082F01AtanMagnitude) = N3.frac (11801935787500000000) (1220864724172070495941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G021082F01AtanReduced = N3.frac (11801935787500000000) (1220864724172070495941) := rfl
  have hInt14 : (1220864724172070495941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1220864724172070495941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11801935787500000000 : Int) * 1220864724172070495941 = (11801935787500000000 : Int) * 1220864724172070495941 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G021082F01AtanMagnitude) = q11EdgeS000G021082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G021082F01AtanIndex_exact : atIdx q11EdgeS000G021082F01AtanReduced = q11EdgeS000G021082F01AtanIndex := by
  have hBridge1 : q11EdgeS000G021082F01AtanReduced = N3.frac (11801935787500000000) (1220864724172070495941) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1220864724172070495941 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1220864724172070495940 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (11801935787500000000 : Int) * 8 < (1 : Int) * 1220864724172070495941 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1126449237872070495940 rfl
  have hBridge13 : q11EdgeS000G021082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G021082F01AtanIndex]
theorem q11EdgeS000G021082F01AtanRatio_exact : (q11EdgeS000G021082F01AtanReduced - (q11EdgeS000G021082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G021082F01AtanReduced * ((q11EdgeS000G021082F01AtanIndex : Rat) / 4)) = q11EdgeS000G021082F01AtanRatio := by
  have hBridge1 : q11EdgeS000G021082F01AtanReduced = N3.frac (11801935787500000000) (1220864724172070495941) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G021082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G021082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G021082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G021082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1220864724172070495941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1220864724172070495941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((11801935787500000000 : Int) * 1 - (0 : Int) * 1220864724172070495941) * (1220864724172070495941 : Int) = (11801935787500000000 : Int) * 1220864724172070495941 * 1 := rfl
  have hBridge16 : (q11EdgeS000G021082F01AtanReduced - ((q11EdgeS000G021082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (11801935787500000000) (1220864724172070495941) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1220864724172070495941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11801935787500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1220864724172070495941 * 1 := rfl
  have hBridge22 : (q11EdgeS000G021082F01AtanReduced * ((q11EdgeS000G021082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G021082F01AtanReduced * ((q11EdgeS000G021082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1220864724172070495941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1220864724172070495941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (11801935787500000000 : Int) * 1 * (1220864724172070495941 : Int) = (11801935787500000000 : Int) * 1220864724172070495941 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G021082F01AtanReduced - ((q11EdgeS000G021082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G021082F01AtanReduced * ((q11EdgeS000G021082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (11801935787500000000) (1220864724172070495941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G021082F01AtanRatio = N3.frac (11801935787500000000) (1220864724172070495941) := rfl
  have hInt35 : (1220864724172070495941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1220864724172070495941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (11801935787500000000 : Int) * 1220864724172070495941 = (11801935787500000000 : Int) * 1220864724172070495941 := rfl
  have hBridge38 : ((q11EdgeS000G021082F01AtanReduced - ((q11EdgeS000G021082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G021082F01AtanReduced * ((q11EdgeS000G021082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G021082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G021082F01AtanDown_exact : rdn q11EdgeS000G021082F01AtanRatio = q11EdgeS000G021082F01AtanDown := by
  have hBridge1 : q11EdgeS000G021082F01AtanRatio = N3.frac (11801935787500000000) (1220864724172070495941) := rfl
  have hInt2 : 0 < (1220864724172070495941 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (10628831656 : Int) * 1220864724172070495941 ≤ (11801935787500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 648142155278679691704 rfl
  have hInt4 : (11801935787500000000 : Int) * 1099511627776 < ((10628831656 : Int)+1) * 1220864724172070495941 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 572722568893390804236 rfl
  have hBridge5 : (rdn q11EdgeS000G021082F01AtanRatio) = N3.frac (10628831656) 1099511627776 := root129_rdn_cert (10628831656 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G021082F01AtanDown = N3.frac (1328603957) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10628831656 : Int) * 137438953472 = (1328603957 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G021082F01AtanRatio) = q11EdgeS000G021082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G021082F01AtanUp_exact : rup q11EdgeS000G021082F01AtanRatio = q11EdgeS000G021082F01AtanUp := by
  have hBridge1 : q11EdgeS000G021082F01AtanRatio = N3.frac (11801935787500000000) (1220864724172070495941) := rfl
  have hInt2 : 0 < (1220864724172070495941 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((10628831657 : Int)-1) * 1220864724172070495941 < (11801935787500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 648142155278679691703 rfl
  have hInt4 : (11801935787500000000 : Int) * 1099511627776 ≤ (10628831657 : Int) * 1220864724172070495941 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 572722568893390804237 rfl
  have hBridge5 : (rup q11EdgeS000G021082F01AtanRatio) = N3.frac (10628831657) 1099511627776 := root129_rup_cert (10628831657 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G021082F01AtanUp = N3.frac (10628831657) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10628831657 : Int) * 1099511627776 = (10628831657 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G021082F01AtanRatio) = q11EdgeS000G021082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G021082F01AtanH0 : Rat := ((8332745296669193638325165568279573198221282750096891495263671938717217941873740363290633687069855684035279393376637 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS000G021082F01AtanH1 : Rat := ((147040290230619665643665390977367697358091602958038454551899557784796157661103396255267534427 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS000G021082F01AtanH2 : Rat := ((4670499011796539299052745466778640108812696758673162961811766216342797 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS000G021082F01AtanH3 : Rat := ((35321813143772036222503457890778025099372136975 : Rat) / (693 * 2 ^ 148))
def q11EdgeS000G021082F01AtanH4 : Rat := ((207768238549993384881983 : Rat) / (99 * 2 ^ 74))
def q11EdgeS000G021082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G021082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G021082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G021082F01AtanP1 : Rat := ((1765188474556057849 : Rat) / (1 * 2 ^ 74))
def q11EdgeS000G021082F01AtanP2 : Rat := ((3115890350705542488173265183434506801 : Rat) / (1 * 2 ^ 148))
def q11EdgeS000G021082F01AtanP3 : Rat := ((5500133735045856654173908605095820916206993958139931049 : Rat) / (1 * 2 ^ 222))
def q11EdgeS000G021082F01AtanP4 : Rat := ((9708772677619908561325922428726841237728878150651515065968815326115253601 : Rat) / (1 * 2 ^ 296))
def q11EdgeS000G021082F01AtanP5 : Rat := ((17137813632619419596933737222794283660925612795696507614719881873266909403390076317461564249 : Rat) / (1 * 2 ^ 370))
def q11EdgeS000G021082F01AtanP6 : Rat := ((30251471103389485686194389384120660506990639020340533643738644702385535456449267487290477295378784582474240401 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS000G021082F01AtanH6_exact : hsum (-q11EdgeS000G021082F01AtanDown ^ 2) 6 0 = q11EdgeS000G021082F01AtanH6 := by
  have hBridge1 : q11EdgeS000G021082F01AtanDown = N3.frac (1328603957) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1328603957 : Int) * (1328603957 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1765188474556057849 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G021082F01AtanDown * q11EdgeS000G021082F01AtanDown) = N3.frac (1765188474556057849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F01AtanDown ^ 2) = (q11EdgeS000G021082F01AtanDown * q11EdgeS000G021082F01AtanDown) := pow_two q11EdgeS000G021082F01AtanDown
  have hBridge8 : (q11EdgeS000G021082F01AtanDown ^ 2) = N3.frac (1765188474556057849) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082F01AtanDown ^ 2)) = N3.frac (-1765188474556057849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1765188474556057849) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G021082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G021082F01AtanH5_exact : hsum (-q11EdgeS000G021082F01AtanDown ^ 2) 5 1 = q11EdgeS000G021082F01AtanH5 := by
  have hBridge1 : q11EdgeS000G021082F01AtanDown = N3.frac (1328603957) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1328603957 : Int) * (1328603957 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1765188474556057849 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G021082F01AtanDown * q11EdgeS000G021082F01AtanDown) = N3.frac (1765188474556057849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F01AtanDown ^ 2) = (q11EdgeS000G021082F01AtanDown * q11EdgeS000G021082F01AtanDown) := pow_two q11EdgeS000G021082F01AtanDown
  have hBridge8 : (q11EdgeS000G021082F01AtanDown ^ 2) = N3.frac (1765188474556057849) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082F01AtanDown ^ 2)) = N3.frac (-1765188474556057849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1765188474556057849) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1765188474556057849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G021082F01AtanDown ^ 2)) * q11EdgeS000G021082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G021082F01AtanDown ^ 2)) * q11EdgeS000G021082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G021082F01AtanDown ^ 2)) * q11EdgeS000G021082F01AtanH6)) = q11EdgeS000G021082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082F01AtanDown ^ 2) 5 0 q11EdgeS000G021082F01AtanH6 q11EdgeS000G021082F01AtanH5 q11EdgeS000G021082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d192129f6bdd3066 : q11EdgeS000G021082F01AtanH4 = N3.frac (207768238549993384881983) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G021082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082F01AtanH4_exact : hsum (-q11EdgeS000G021082F01AtanDown ^ 2) 4 2 = q11EdgeS000G021082F01AtanH4 := by
  have hBridge1 : q11EdgeS000G021082F01AtanDown = N3.frac (1328603957) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1328603957 : Int) * (1328603957 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1765188474556057849 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G021082F01AtanDown * q11EdgeS000G021082F01AtanDown) = N3.frac (1765188474556057849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F01AtanDown ^ 2) = (q11EdgeS000G021082F01AtanDown * q11EdgeS000G021082F01AtanDown) := pow_two q11EdgeS000G021082F01AtanDown
  have hBridge8 : (q11EdgeS000G021082F01AtanDown ^ 2) = N3.frac (1765188474556057849) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082F01AtanDown ^ 2)) = N3.frac (-1765188474556057849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1765188474556057849) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082F01AtanH4 = N3.frac (207768238549993384881983) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_d192129f6bdd3066
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1765188474556057849 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-1765188474556057849 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G021082F01AtanDown ^ 2)) * q11EdgeS000G021082F01AtanH5) = N3.frac (-1765188474556057849) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-1765188474556057849 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207768238549993384881983 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G021082F01AtanDown ^ 2)) * q11EdgeS000G021082F01AtanH5)) = N3.frac (207768238549993384881983) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207768238549993384881983 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207768238549993384881983 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G021082F01AtanDown ^ 2)) * q11EdgeS000G021082F01AtanH5)) = q11EdgeS000G021082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082F01AtanDown ^ 2) 4 1 q11EdgeS000G021082F01AtanH5 q11EdgeS000G021082F01AtanH4 q11EdgeS000G021082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b318860b505ac8db : q11EdgeS000G021082F01AtanH3 = N3.frac (35321813143772036222503457890778025099372136975) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G021082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082F01AtanH3_exact : hsum (-q11EdgeS000G021082F01AtanDown ^ 2) 3 3 = q11EdgeS000G021082F01AtanH3 := by
  have hBridge1 : q11EdgeS000G021082F01AtanDown = N3.frac (1328603957) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1328603957 : Int) * (1328603957 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1765188474556057849 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G021082F01AtanDown * q11EdgeS000G021082F01AtanDown) = N3.frac (1765188474556057849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F01AtanDown ^ 2) = (q11EdgeS000G021082F01AtanDown * q11EdgeS000G021082F01AtanDown) := pow_two q11EdgeS000G021082F01AtanDown
  have hBridge8 : (q11EdgeS000G021082F01AtanDown ^ 2) = N3.frac (1765188474556057849) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082F01AtanDown ^ 2)) = N3.frac (-1765188474556057849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1765188474556057849) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082F01AtanH3 = N3.frac (35321813143772036222503457890778025099372136975) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_b318860b505ac8db
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082F01AtanH4 = N3.frac (207768238549993384881983) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_d192129f6bdd3066
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1765188474556057849 : Int) * (207768238549993384881983 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-366750100067261955588550442425646585834567 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G021082F01AtanDown ^ 2)) * q11EdgeS000G021082F01AtanH4) = N3.frac (-366750100067261955588550442425646585834567) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-366750100067261955588550442425646585834567 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35321813143772036222503457890778025099372136975 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G021082F01AtanDown ^ 2)) * q11EdgeS000G021082F01AtanH4)) = N3.frac (35321813143772036222503457890778025099372136975) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35321813143772036222503457890778025099372136975 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35321813143772036222503457890778025099372136975 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G021082F01AtanDown ^ 2)) * q11EdgeS000G021082F01AtanH4)) = q11EdgeS000G021082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082F01AtanDown ^ 2) 3 2 q11EdgeS000G021082F01AtanH4 q11EdgeS000G021082F01AtanH3 q11EdgeS000G021082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b7a2aeb92f1814ed : q11EdgeS000G021082F01AtanH2 = N3.frac (4670499011796539299052745466778640108812696758673162961811766216342797) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G021082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082F01AtanH2_exact : hsum (-q11EdgeS000G021082F01AtanDown ^ 2) 2 4 = q11EdgeS000G021082F01AtanH2 := by
  have hBridge1 : q11EdgeS000G021082F01AtanDown = N3.frac (1328603957) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1328603957 : Int) * (1328603957 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1765188474556057849 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G021082F01AtanDown * q11EdgeS000G021082F01AtanDown) = N3.frac (1765188474556057849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F01AtanDown ^ 2) = (q11EdgeS000G021082F01AtanDown * q11EdgeS000G021082F01AtanDown) := pow_two q11EdgeS000G021082F01AtanDown
  have hBridge8 : (q11EdgeS000G021082F01AtanDown ^ 2) = N3.frac (1765188474556057849) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082F01AtanDown ^ 2)) = N3.frac (-1765188474556057849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1765188474556057849) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082F01AtanH2 = N3.frac (4670499011796539299052745466778640108812696758673162961811766216342797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_b7a2aeb92f1814ed
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082F01AtanH3 = N3.frac (35321813143772036222503457890778025099372136975) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_b318860b505ac8db
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1765188474556057849 : Int) * (35321813143772036222503457890778025099372136975 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-62349657461809074662979409502181078987702506398244107886851866775 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G021082F01AtanDown ^ 2)) * q11EdgeS000G021082F01AtanH3) = N3.frac (-62349657461809074662979409502181078987702506398244107886851866775) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-62349657461809074662979409502181078987702506398244107886851866775 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4670499011796539299052745466778640108812696758673162961811766216342797 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G021082F01AtanDown ^ 2)) * q11EdgeS000G021082F01AtanH3)) = N3.frac (4670499011796539299052745466778640108812696758673162961811766216342797) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4670499011796539299052745466778640108812696758673162961811766216342797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4670499011796539299052745466778640108812696758673162961811766216342797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G021082F01AtanDown ^ 2)) * q11EdgeS000G021082F01AtanH3)) = q11EdgeS000G021082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082F01AtanDown ^ 2) 2 3 q11EdgeS000G021082F01AtanH3 q11EdgeS000G021082F01AtanH2 q11EdgeS000G021082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9261616f6f2de383 : q11EdgeS000G021082F01AtanH1 = N3.frac (147040290230619665643665390977367697358091602958038454551899557784796157661103396255267534427) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G021082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082F01AtanH1_exact : hsum (-q11EdgeS000G021082F01AtanDown ^ 2) 1 5 = q11EdgeS000G021082F01AtanH1 := by
  have hBridge1 : q11EdgeS000G021082F01AtanDown = N3.frac (1328603957) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1328603957 : Int) * (1328603957 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1765188474556057849 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G021082F01AtanDown * q11EdgeS000G021082F01AtanDown) = N3.frac (1765188474556057849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F01AtanDown ^ 2) = (q11EdgeS000G021082F01AtanDown * q11EdgeS000G021082F01AtanDown) := pow_two q11EdgeS000G021082F01AtanDown
  have hBridge8 : (q11EdgeS000G021082F01AtanDown ^ 2) = N3.frac (1765188474556057849) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082F01AtanDown ^ 2)) = N3.frac (-1765188474556057849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1765188474556057849) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082F01AtanH1 = N3.frac (147040290230619665643665390977367697358091602958038454551899557784796157661103396255267534427) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_9261616f6f2de383
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082F01AtanH2 = N3.frac (4670499011796539299052745466778640108812696758673162961811766216342797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_b7a2aeb92f1814ed
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1765188474556057849 : Int) * (4670499011796539299052745466778640108812696758673162961811766216342797 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-8244311026048708838032154684288642811271709721318540896830902973242415562472222346463653 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G021082F01AtanDown ^ 2)) * q11EdgeS000G021082F01AtanH2) = N3.frac (-8244311026048708838032154684288642811271709721318540896830902973242415562472222346463653) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-8244311026048708838032154684288642811271709721318540896830902973242415562472222346463653 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (147040290230619665643665390977367697358091602958038454551899557784796157661103396255267534427 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G021082F01AtanDown ^ 2)) * q11EdgeS000G021082F01AtanH2)) = N3.frac (147040290230619665643665390977367697358091602958038454551899557784796157661103396255267534427) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (147040290230619665643665390977367697358091602958038454551899557784796157661103396255267534427 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (147040290230619665643665390977367697358091602958038454551899557784796157661103396255267534427 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G021082F01AtanDown ^ 2)) * q11EdgeS000G021082F01AtanH2)) = q11EdgeS000G021082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082F01AtanDown ^ 2) 1 4 q11EdgeS000G021082F01AtanH2 q11EdgeS000G021082F01AtanH1 q11EdgeS000G021082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_52fb26dcac98fa35 : q11EdgeS000G021082F01AtanH0 = N3.frac (8332745296669193638325165568279573198221282750096891495263671938717217941873740363290633687069855684035279393376637) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G021082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082F01AtanH0_exact : hsum (-q11EdgeS000G021082F01AtanDown ^ 2) 0 6 = q11EdgeS000G021082F01AtanH0 := by
  have hBridge1 : q11EdgeS000G021082F01AtanDown = N3.frac (1328603957) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1328603957 : Int) * (1328603957 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1765188474556057849 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G021082F01AtanDown * q11EdgeS000G021082F01AtanDown) = N3.frac (1765188474556057849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F01AtanDown ^ 2) = (q11EdgeS000G021082F01AtanDown * q11EdgeS000G021082F01AtanDown) := pow_two q11EdgeS000G021082F01AtanDown
  have hBridge8 : (q11EdgeS000G021082F01AtanDown ^ 2) = N3.frac (1765188474556057849) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082F01AtanDown ^ 2)) = N3.frac (-1765188474556057849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1765188474556057849) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082F01AtanH0 = N3.frac (8332745296669193638325165568279573198221282750096891495263671938717217941873740363290633687069855684035279393376637) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_52fb26dcac98fa35
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082F01AtanH1 = N3.frac (147040290230619665643665390977367697358091602958038454551899557784796157661103396255267534427) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_9261616f6f2de383
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1765188474556057849 : Int) * (147040290230619665643665390977367697358091602958038454551899557784796157661103396255267534427 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-259553825610467543173906024480868832019042637652737185109594834504832676908731469524551039045237314511011067523 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G021082F01AtanDown ^ 2)) * q11EdgeS000G021082F01AtanH1) = N3.frac (-259553825610467543173906024480868832019042637652737185109594834504832676908731469524551039045237314511011067523) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-259553825610467543173906024480868832019042637652737185109594834504832676908731469524551039045237314511011067523 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8332745296669193638325165568279573198221282750096891495263671938717217941873740363290633687069855684035279393376637 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G021082F01AtanDown ^ 2)) * q11EdgeS000G021082F01AtanH1)) = N3.frac (8332745296669193638325165568279573198221282750096891495263671938717217941873740363290633687069855684035279393376637) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8332745296669193638325165568279573198221282750096891495263671938717217941873740363290633687069855684035279393376637 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8332745296669193638325165568279573198221282750096891495263671938717217941873740363290633687069855684035279393376637 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G021082F01AtanDown ^ 2)) * q11EdgeS000G021082F01AtanH1)) = q11EdgeS000G021082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082F01AtanDown ^ 2) 0 5 q11EdgeS000G021082F01AtanH1 q11EdgeS000G021082F01AtanH0 q11EdgeS000G021082F01AtanH1_exact hBridge33
theorem q11EdgeS000G021082F01AtanP0_exact : (q11EdgeS000G021082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G021082F01AtanP0 := by
  have hBridge1 : q11EdgeS000G021082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G021082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6705b89c71a1c72a : q11EdgeS000G021082F01AtanP1 = N3.frac (1765188474556057849) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G021082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082F01AtanP1_exact : (q11EdgeS000G021082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G021082F01AtanP1 := by
  have hBridge1 : q11EdgeS000G021082F01AtanP1 = N3.frac (1765188474556057849) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_6705b89c71a1c72a
  have hBridge2 : q11EdgeS000G021082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G021082F01AtanDown = N3.frac (1328603957) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1328603957 : Int) * (1328603957 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1765188474556057849 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G021082F01AtanDown * q11EdgeS000G021082F01AtanDown) = N3.frac (1765188474556057849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082F01AtanDown ^ 2) = (q11EdgeS000G021082F01AtanDown * q11EdgeS000G021082F01AtanDown) := pow_two q11EdgeS000G021082F01AtanDown
  have hBridge10 : (q11EdgeS000G021082F01AtanDown ^ 2) = N3.frac (1765188474556057849) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1765188474556057849 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1765188474556057849 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082F01AtanP0 * (q11EdgeS000G021082F01AtanDown ^ 2)) = N3.frac (1765188474556057849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1765188474556057849 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (1765188474556057849 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082F01AtanP0 * (q11EdgeS000G021082F01AtanDown ^ 2)) = q11EdgeS000G021082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082F01AtanDown ^ 2) 0 q11EdgeS000G021082F01AtanP0 q11EdgeS000G021082F01AtanP1 q11EdgeS000G021082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fec2a0a8956e1328 : q11EdgeS000G021082F01AtanP2 = N3.frac (3115890350705542488173265183434506801) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G021082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082F01AtanP2_exact : (q11EdgeS000G021082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G021082F01AtanP2 := by
  have hBridge1 : q11EdgeS000G021082F01AtanP2 = N3.frac (3115890350705542488173265183434506801) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_fec2a0a8956e1328
  have hBridge2 : q11EdgeS000G021082F01AtanP1 = N3.frac (1765188474556057849) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_6705b89c71a1c72a
  have hBridge3 : q11EdgeS000G021082F01AtanDown = N3.frac (1328603957) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1328603957 : Int) * (1328603957 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1765188474556057849 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G021082F01AtanDown * q11EdgeS000G021082F01AtanDown) = N3.frac (1765188474556057849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082F01AtanDown ^ 2) = (q11EdgeS000G021082F01AtanDown * q11EdgeS000G021082F01AtanDown) := pow_two q11EdgeS000G021082F01AtanDown
  have hBridge10 : (q11EdgeS000G021082F01AtanDown ^ 2) = N3.frac (1765188474556057849) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1765188474556057849 : Int) * (1765188474556057849 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (3115890350705542488173265183434506801 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082F01AtanP1 * (q11EdgeS000G021082F01AtanDown ^ 2)) = N3.frac (3115890350705542488173265183434506801) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3115890350705542488173265183434506801 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (3115890350705542488173265183434506801 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082F01AtanP1 * (q11EdgeS000G021082F01AtanDown ^ 2)) = q11EdgeS000G021082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082F01AtanDown ^ 2) 1 q11EdgeS000G021082F01AtanP1 q11EdgeS000G021082F01AtanP2 q11EdgeS000G021082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1c6bcb188a1fc62c : q11EdgeS000G021082F01AtanP3 = N3.frac (5500133735045856654173908605095820916206993958139931049) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G021082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082F01AtanP3_exact : (q11EdgeS000G021082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G021082F01AtanP3 := by
  have hBridge1 : q11EdgeS000G021082F01AtanP3 = N3.frac (5500133735045856654173908605095820916206993958139931049) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_1c6bcb188a1fc62c
  have hBridge2 : q11EdgeS000G021082F01AtanP2 = N3.frac (3115890350705542488173265183434506801) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_fec2a0a8956e1328
  have hBridge3 : q11EdgeS000G021082F01AtanDown = N3.frac (1328603957) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1328603957 : Int) * (1328603957 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1765188474556057849 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G021082F01AtanDown * q11EdgeS000G021082F01AtanDown) = N3.frac (1765188474556057849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082F01AtanDown ^ 2) = (q11EdgeS000G021082F01AtanDown * q11EdgeS000G021082F01AtanDown) := pow_two q11EdgeS000G021082F01AtanDown
  have hBridge10 : (q11EdgeS000G021082F01AtanDown ^ 2) = N3.frac (1765188474556057849) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3115890350705542488173265183434506801 : Int) * (1765188474556057849 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (5500133735045856654173908605095820916206993958139931049 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082F01AtanP2 * (q11EdgeS000G021082F01AtanDown ^ 2)) = N3.frac (5500133735045856654173908605095820916206993958139931049) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5500133735045856654173908605095820916206993958139931049 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (5500133735045856654173908605095820916206993958139931049 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082F01AtanP2 * (q11EdgeS000G021082F01AtanDown ^ 2)) = q11EdgeS000G021082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082F01AtanDown ^ 2) 2 q11EdgeS000G021082F01AtanP2 q11EdgeS000G021082F01AtanP3 q11EdgeS000G021082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d04286b61b81ffde : q11EdgeS000G021082F01AtanP4 = N3.frac (9708772677619908561325922428726841237728878150651515065968815326115253601) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G021082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082F01AtanP4_exact : (q11EdgeS000G021082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G021082F01AtanP4 := by
  have hBridge1 : q11EdgeS000G021082F01AtanP4 = N3.frac (9708772677619908561325922428726841237728878150651515065968815326115253601) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_d04286b61b81ffde
  have hBridge2 : q11EdgeS000G021082F01AtanP3 = N3.frac (5500133735045856654173908605095820916206993958139931049) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_1c6bcb188a1fc62c
  have hBridge3 : q11EdgeS000G021082F01AtanDown = N3.frac (1328603957) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1328603957 : Int) * (1328603957 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1765188474556057849 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G021082F01AtanDown * q11EdgeS000G021082F01AtanDown) = N3.frac (1765188474556057849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082F01AtanDown ^ 2) = (q11EdgeS000G021082F01AtanDown * q11EdgeS000G021082F01AtanDown) := pow_two q11EdgeS000G021082F01AtanDown
  have hBridge10 : (q11EdgeS000G021082F01AtanDown ^ 2) = N3.frac (1765188474556057849) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5500133735045856654173908605095820916206993958139931049 : Int) * (1765188474556057849 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (9708772677619908561325922428726841237728878150651515065968815326115253601 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082F01AtanP3 * (q11EdgeS000G021082F01AtanDown ^ 2)) = N3.frac (9708772677619908561325922428726841237728878150651515065968815326115253601) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9708772677619908561325922428726841237728878150651515065968815326115253601 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (9708772677619908561325922428726841237728878150651515065968815326115253601 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082F01AtanP3 * (q11EdgeS000G021082F01AtanDown ^ 2)) = q11EdgeS000G021082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082F01AtanDown ^ 2) 3 q11EdgeS000G021082F01AtanP3 q11EdgeS000G021082F01AtanP4 q11EdgeS000G021082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_47f28ce90bc7837d : q11EdgeS000G021082F01AtanP5 = N3.frac (17137813632619419596933737222794283660925612795696507614719881873266909403390076317461564249) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G021082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082F01AtanP5_exact : (q11EdgeS000G021082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G021082F01AtanP5 := by
  have hBridge1 : q11EdgeS000G021082F01AtanP5 = N3.frac (17137813632619419596933737222794283660925612795696507614719881873266909403390076317461564249) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_47f28ce90bc7837d
  have hBridge2 : q11EdgeS000G021082F01AtanP4 = N3.frac (9708772677619908561325922428726841237728878150651515065968815326115253601) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_d04286b61b81ffde
  have hBridge3 : q11EdgeS000G021082F01AtanDown = N3.frac (1328603957) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1328603957 : Int) * (1328603957 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1765188474556057849 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G021082F01AtanDown * q11EdgeS000G021082F01AtanDown) = N3.frac (1765188474556057849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082F01AtanDown ^ 2) = (q11EdgeS000G021082F01AtanDown * q11EdgeS000G021082F01AtanDown) := pow_two q11EdgeS000G021082F01AtanDown
  have hBridge10 : (q11EdgeS000G021082F01AtanDown ^ 2) = N3.frac (1765188474556057849) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9708772677619908561325922428726841237728878150651515065968815326115253601 : Int) * (1765188474556057849 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (17137813632619419596933737222794283660925612795696507614719881873266909403390076317461564249 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082F01AtanP4 * (q11EdgeS000G021082F01AtanDown ^ 2)) = N3.frac (17137813632619419596933737222794283660925612795696507614719881873266909403390076317461564249) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17137813632619419596933737222794283660925612795696507614719881873266909403390076317461564249 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (17137813632619419596933737222794283660925612795696507614719881873266909403390076317461564249 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082F01AtanP4 * (q11EdgeS000G021082F01AtanDown ^ 2)) = q11EdgeS000G021082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082F01AtanDown ^ 2) 4 q11EdgeS000G021082F01AtanP4 q11EdgeS000G021082F01AtanP5 q11EdgeS000G021082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_04554c6646f22635 : q11EdgeS000G021082F01AtanP6 = N3.frac (30251471103389485686194389384120660506990639020340533643738644702385535456449267487290477295378784582474240401) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS000G021082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082F01AtanP6_exact : (q11EdgeS000G021082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G021082F01AtanP6 := by
  have hBridge1 : q11EdgeS000G021082F01AtanP6 = N3.frac (30251471103389485686194389384120660506990639020340533643738644702385535456449267487290477295378784582474240401) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_04554c6646f22635
  have hBridge2 : q11EdgeS000G021082F01AtanP5 = N3.frac (17137813632619419596933737222794283660925612795696507614719881873266909403390076317461564249) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_47f28ce90bc7837d
  have hBridge3 : q11EdgeS000G021082F01AtanDown = N3.frac (1328603957) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1328603957 : Int) * (1328603957 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1765188474556057849 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G021082F01AtanDown * q11EdgeS000G021082F01AtanDown) = N3.frac (1765188474556057849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082F01AtanDown ^ 2) = (q11EdgeS000G021082F01AtanDown * q11EdgeS000G021082F01AtanDown) := pow_two q11EdgeS000G021082F01AtanDown
  have hBridge10 : (q11EdgeS000G021082F01AtanDown ^ 2) = N3.frac (1765188474556057849) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17137813632619419596933737222794283660925612795696507614719881873266909403390076317461564249 : Int) * (1765188474556057849 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (30251471103389485686194389384120660506990639020340533643738644702385535456449267487290477295378784582474240401 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082F01AtanP5 * (q11EdgeS000G021082F01AtanDown ^ 2)) = N3.frac (30251471103389485686194389384120660506990639020340533643738644702385535456449267487290477295378784582474240401) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30251471103389485686194389384120660506990639020340533643738644702385535456449267487290477295378784582474240401 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (30251471103389485686194389384120660506990639020340533643738644702385535456449267487290477295378784582474240401 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082F01AtanP5 * (q11EdgeS000G021082F01AtanDown ^ 2)) = q11EdgeS000G021082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082F01AtanDown ^ 2) 5 q11EdgeS000G021082F01AtanP5 q11EdgeS000G021082F01AtanP6 q11EdgeS000G021082F01AtanP5_exact hBridge19
def q11EdgeS000G021082F01AtanSeries : QI := ⟨((2718608560883813502300323783619596363176537586616116383762139824978208933535443180496054195956666099332760281590987873232629121925169498946576995923 : Rat) / (45045 * 2 ^ 481)), ((2718608561139598270549508533907915557366952495786918354774254145038314952257478975603293983900562051366509159435398030207087578230377241641438521773 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS000G021082F01AtanShifted : QI := ⟨((2718608560883813502300323783619596363176537586616116383762139824978208933535443180496054195956666099332760281590987873232629121925169498946576995923 : Rat) / (45045 * 2 ^ 481)), ((2718608561139598270549508533907915557366952495786918354774254145038314952257478975603293983900562051366509159435398030207087578230377241641438521773 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS000G021082F01AtanPositive : QI := ⟨((8374205060656175614045781023321195656082764739010895345145033901991421715944228613404446502709747278934807542311190081150601276836171489078163402158054916705981639 : Rat) / (859165191650390625 * 2 ^ 481)), ((8374205060661054321352745447164162840050665117835723182773142314799335348787752459984388986377030515927012985921750691261521276863424551440416897689036655904975673 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS000G021082F01AtanValue : QI := ⟨((1716480325585 : Rat) / 1099511627776), ((1716480325587 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_6cfd62981a5e19bf : q11EdgeS000G021082F01AtanSeries.lo = N3.frac (2718608560883813502300323783619596363176537586616116383762139824978208933535443180496054195956666099332760281590987873232629121925169498946576995923) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G021082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8528922bc336f659 : q11EdgeS000G021082F01AtanSeries.hi = N3.frac (2718608561139598270549508533907915557366952495786918354774254145038314952257478975603293983900562051366509159435398030207087578230377241641438521773) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G021082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082F01AtanSeries_exact : atser q11EdgeS000G021082F01AtanRatio = q11EdgeS000G021082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G021082F01AtanRatio q11EdgeS000G021082F01AtanDown q11EdgeS000G021082F01AtanUp q11EdgeS000G021082F01AtanH0 q11EdgeS000G021082F01AtanP6 q11EdgeS000G021082F01AtanSeries
    q11EdgeS000G021082F01AtanDown_exact q11EdgeS000G021082F01AtanUp_exact q11EdgeS000G021082F01AtanH0_exact q11EdgeS000G021082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082F01AtanDown = N3.frac (1328603957) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G021082F01AtanUp = N3.frac (10628831657) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G021082F01AtanH0 = N3.frac (8332745296669193638325165568279573198221282750096891495263671938717217941873740363290633687069855684035279393376637) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_52fb26dcac98fa35
  have hBridge7 : q11EdgeS000G021082F01AtanP6 = N3.frac (30251471103389485686194389384120660506990639020340533643738644702385535456449267487290477295378784582474240401) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_04554c6646f22635
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (1328603957 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1328603957 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G021082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (1328603957 : Int) * (8332745296669193638325165568279573198221282750096891495263671938717217941873740363290633687069855684035279393376637 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (11070918373827829587878041826696394633427941623394572174006961296129557261604847441058553457678509997228213929640759509552609 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G021082F01AtanDown * q11EdgeS000G021082F01AtanH0) = N3.frac (11070918373827829587878041826696394633427941623394572174006961296129557261604847441058553457678509997228213929640759509552609) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1328603957 : Int) * (30251471103389485686194389384120660506990639020340533643738644702385535456449267487290477295378784582474240401 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (40192224213034426794872726006941502515041389164383036486562791625406509747002297953365575343058911010125868647337866757 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G021082F01AtanDown * q11EdgeS000G021082F01AtanP6) = N3.frac (40192224213034426794872726006941502515041389164383036486562791625406509747002297953365575343058911010125868647337866757) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (40192224213034426794872726006941502515041389164383036486562791625406509747002297953365575343058911010125868647337866757 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (40192224213034426794872726006941502515041389164383036486562791625406509747002297953365575343058911010125868647337866757 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G021082F01AtanDown * q11EdgeS000G021082F01AtanP6) / (13 : Rat)) = N3.frac (40192224213034426794872726006941502515041389164383036486562791625406509747002297953365575343058911010125868647337866757) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((11070918373827829587878041826696394633427941623394572174006961296129557261604847441058553457678509997228213929640759509552609 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (40192224213034426794872726006941502515041389164383036486562791625406509747002297953365575343058911010125868647337866757 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (2718608560883813502300323783619596363176537586616116383762139824978208933535443180496054195956666099332760281590987873232629121925169498946576995923 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G021082F01AtanDown * q11EdgeS000G021082F01AtanH0) - ((q11EdgeS000G021082F01AtanDown * q11EdgeS000G021082F01AtanP6) / (13 : Rat))) = N3.frac (2718608560883813502300323783619596363176537586616116383762139824978208933535443180496054195956666099332760281590987873232629121925169498946576995923) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((11070918373827829587878041826696394633427941623394572174006961296129557261604847441058553457678509997228213929640759509552609 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (40192224213034426794872726006941502515041389164383036486562791625406509747002297953365575343058911010125868647337866757 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (2718608560883813502300324062151710159505115275084107611866752254215035842709886032376200160023778646058685098414425000630882422097439224997993621933 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G021082F01AtanDown * q11EdgeS000G021082F01AtanH0) + ((q11EdgeS000G021082F01AtanDown * q11EdgeS000G021082F01AtanP6) / (13 : Rat))) = N3.frac (2718608560883813502300324062151710159505115275084107611866752254215035842709886032376200160023778646058685098414425000630882422097439224997993621933) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((10628831657 : Int) * 137438953472 - (1328603957 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS000G021082F01AtanUp - q11EdgeS000G021082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2718608560883813502300324062151710159505115275084107611866752254215035842709886032376200160023778646058685098414425000630882422097439224997993621933 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (2718608561139598270549508533907915557366952495786918354774254145038314952257478975603293983900562051366509159435398030207087578230377241641438521773 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G021082F01AtanDown * q11EdgeS000G021082F01AtanH0) + ((q11EdgeS000G021082F01AtanDown * q11EdgeS000G021082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G021082F01AtanUp - q11EdgeS000G021082F01AtanDown)) = N3.frac (2718608561139598270549508533907915557366952495786918354774254145038314952257478975603293983900562051366509159435398030207087578230377241641438521773) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G021082F01AtanSeries.lo = N3.frac (2718608560883813502300323783619596363176537586616116383762139824978208933535443180496054195956666099332760281590987873232629121925169498946576995923) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6cfd62981a5e19bf
  have hBridge52 : q11EdgeS000G021082F01AtanSeries.hi = N3.frac (2718608561139598270549508533907915557366952495786918354774254145038314952257478975603293983900562051366509159435398030207087578230377241641438521773) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8528922bc336f659
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2718608560883813502300323783619596363176537586616116383762139824978208933535443180496054195956666099332760281590987873232629121925169498946576995923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (2718608560883813502300323783619596363176537586616116383762139824978208933535443180496054195956666099332760281590987873232629121925169498946576995923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G021082F01AtanDown * q11EdgeS000G021082F01AtanH0) - ((q11EdgeS000G021082F01AtanDown * q11EdgeS000G021082F01AtanP6) / (13 : Rat))) = q11EdgeS000G021082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2718608561139598270549508533907915557366952495786918354774254145038314952257478975603293983900562051366509159435398030207087578230377241641438521773 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (2718608561139598270549508533907915557366952495786918354774254145038314952257478975603293983900562051366509159435398030207087578230377241641438521773 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G021082F01AtanDown * q11EdgeS000G021082F01AtanH0) + ((q11EdgeS000G021082F01AtanDown * q11EdgeS000G021082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G021082F01AtanUp - q11EdgeS000G021082F01AtanDown)) = q11EdgeS000G021082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4c7a2eb03fc8797e : q11EdgeS000G021082F01AtanShifted.lo = N3.frac (2718608560883813502300323783619596363176537586616116383762139824978208933535443180496054195956666099332760281590987873232629121925169498946576995923) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G021082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cdfa4dea4cc99985 : q11EdgeS000G021082F01AtanShifted.hi = N3.frac (2718608561139598270549508533907915557366952495786918354774254145038314952257478975603293983900562051366509159435398030207087578230377241641438521773) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G021082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082F01AtanShifted_exact : atanS q11EdgeS000G021082F01AtanReduced = q11EdgeS000G021082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G021082F01AtanReduced q11EdgeS000G021082F01AtanRatio q11EdgeS000G021082F01AtanIndex q11EdgeS000G021082F01AtanSeries q11EdgeS000G021082F01AtanShifted
    q11EdgeS000G021082F01AtanIndex_exact q11EdgeS000G021082F01AtanRatio_exact q11EdgeS000G021082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082F01AtanSeries.lo = N3.frac (2718608560883813502300323783619596363176537586616116383762139824978208933535443180496054195956666099332760281590987873232629121925169498946576995923) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6cfd62981a5e19bf
  have hBridge5 : q11EdgeS000G021082F01AtanSeries.hi = N3.frac (2718608561139598270549508533907915557366952495786918354774254145038314952257478975603293983900562051366509159435398030207087578230377241641438521773) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8528922bc336f659
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (2718608560883813502300323783619596363176537586616116383762139824978208933535443180496054195956666099332760281590987873232629121925169498946576995923 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (2718608560883813502300323783619596363176537586616116383762139824978208933535443180496054195956666099332760281590987873232629121925169498946576995923 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G021082F01AtanSeries.lo) = N3.frac (2718608560883813502300323783619596363176537586616116383762139824978208933535443180496054195956666099332760281590987873232629121925169498946576995923) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (2718608561139598270549508533907915557366952495786918354774254145038314952257478975603293983900562051366509159435398030207087578230377241641438521773 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (2718608561139598270549508533907915557366952495786918354774254145038314952257478975603293983900562051366509159435398030207087578230377241641438521773 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G021082F01AtanSeries.hi) = N3.frac (2718608561139598270549508533907915557366952495786918354774254145038314952257478975603293983900562051366509159435398030207087578230377241641438521773) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G021082F01AtanShifted.lo = N3.frac (2718608560883813502300323783619596363176537586616116383762139824978208933535443180496054195956666099332760281590987873232629121925169498946576995923) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4c7a2eb03fc8797e
  have hBridge17 : q11EdgeS000G021082F01AtanShifted.hi = N3.frac (2718608561139598270549508533907915557366952495786918354774254145038314952257478975603293983900562051366509159435398030207087578230377241641438521773) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_cdfa4dea4cc99985
  have hInt18 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (2718608560883813502300323783619596363176537586616116383762139824978208933535443180496054195956666099332760281590987873232629121925169498946576995923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (2718608560883813502300323783619596363176537586616116383762139824978208933535443180496054195956666099332760281590987873232629121925169498946576995923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G021082F01AtanSeries.lo) = q11EdgeS000G021082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (2718608561139598270549508533907915557366952495786918354774254145038314952257478975603293983900562051366509159435398030207087578230377241641438521773 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (2718608561139598270549508533907915557366952495786918354774254145038314952257478975603293983900562051366509159435398030207087578230377241641438521773 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G021082F01AtanSeries.hi) = q11EdgeS000G021082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G021082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_df53773973768e93 : q11EdgeS000G021082F01AtanPositive.lo = N3.frac (8374205060656175614045781023321195656082764739010895345145033901991421715944228613404446502709747278934807542311190081150601276836171489078163402158054916705981639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G021082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5e71c8f9bf925f39 : q11EdgeS000G021082F01AtanPositive.hi = N3.frac (8374205060661054321352745447164162840050665117835723182773142314799335348787752459984388986377030515927012985921750691261521276863424551440416897689036655904975673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G021082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082F01AtanPositive_exact : atanP q11EdgeS000G021082F01AtanMagnitude = q11EdgeS000G021082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G021082F01AtanMagnitude q11EdgeS000G021082F01AtanReduced q11EdgeS000G021082F01AtanShifted q11EdgeS000G021082F01AtanPositive
    q11EdgeS000G021082F01AtanReduced_exact q11EdgeS000G021082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082F01AtanMagnitude = N3.frac (1220864724172070495941) (11801935787500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11801935787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11801935787499999999 rfl
  have hInt7 : (1 : Int) * 11801935787500000000 < (1220864724172070495941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1209062788384570495940 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G021082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G021082F01AtanShifted.lo = N3.frac (2718608560883813502300323783619596363176537586616116383762139824978208933535443180496054195956666099332760281590987873232629121925169498946576995923) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4c7a2eb03fc8797e
  have hBridge24 : q11EdgeS000G021082F01AtanShifted.hi = N3.frac (2718608561139598270549508533907915557366952495786918354774254145038314952257478975603293983900562051366509159435398030207087578230377241641438521773) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_cdfa4dea4cc99985
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (2718608561139598270549508533907915557366952495786918354774254145038314952257478975603293983900562051366509159435398030207087578230377241641438521773 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8374205060656175614045781023321195656082764739010895345145033901991421715944228613404446502709747278934807542311190081150601276836171489078163402158054916705981639 : Int) * 100000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G021082F01AtanShifted.hi) = N3.frac (8374205060656175614045781023321195656082764739010895345145033901991421715944228613404446502709747278934807542311190081150601276836171489078163402158054916705981639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (2718608560883813502300323783619596363176537586616116383762139824978208933535443180496054195956666099332760281590987873232629121925169498946576995923 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8374205060661054321352745447164162840050665117835723182773142314799335348787752459984388986377030515927012985921750691261521276863424551440416897689036655904975673 : Int) * 200000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G021082F01AtanShifted.lo) = N3.frac (8374205060661054321352745447164162840050665117835723182773142314799335348787752459984388986377030515927012985921750691261521276863424551440416897689036655904975673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G021082F01AtanPositive.lo = N3.frac (8374205060656175614045781023321195656082764739010895345145033901991421715944228613404446502709747278934807542311190081150601276836171489078163402158054916705981639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_df53773973768e93
  have hBridge46 : q11EdgeS000G021082F01AtanPositive.hi = N3.frac (8374205060661054321352745447164162840050665117835723182773142314799335348787752459984388986377030515927012985921750691261521276863424551440416897689036655904975673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5e71c8f9bf925f39
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (8374205060656175614045781023321195656082764739010895345145033901991421715944228613404446502709747278934807542311190081150601276836171489078163402158054916705981639 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8374205060656175614045781023321195656082764739010895345145033901991421715944228613404446502709747278934807542311190081150601276836171489078163402158054916705981639 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G021082F01AtanShifted.hi) = q11EdgeS000G021082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (8374205060661054321352745447164162840050665117835723182773142314799335348787752459984388986377030515927012985921750691261521276863424551440416897689036655904975673 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8374205060661054321352745447164162840050665117835723182773142314799335348787752459984388986377030515927012985921750691261521276863424551440416897689036655904975673 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G021082F01AtanShifted.lo) = q11EdgeS000G021082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G021082F01AtanValue_exact : atanI q11EdgeS000G021082F01AtanArgument = q11EdgeS000G021082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G021082F01AtanArgument q11EdgeS000G021082F01AtanMagnitude q11EdgeS000G021082F01AtanPositive q11EdgeS000G021082F01AtanValue
    q11EdgeS000G021082F01AtanMagnitude_exact q11EdgeS000G021082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082F01AtanArgument = N3.frac (1220864724172070495941) (11801935787500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11801935787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11801935787499999999 rfl
  have hInt7 : (0 : Int) * 11801935787500000000 ≤ (1220864724172070495941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1220864724172070495941 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G021082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G021082F01AtanPositive.lo = N3.frac (8374205060656175614045781023321195656082764739010895345145033901991421715944228613404446502709747278934807542311190081150601276836171489078163402158054916705981639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_df53773973768e93
  have hBridge10 : q11EdgeS000G021082F01AtanPositive.hi = N3.frac (8374205060661054321352745447164162840050665117835723182773142314799335348787752459984388986377030515927012985921750691261521276863424551440416897689036655904975673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5e71c8f9bf925f39
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1716480325585 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (8374205060656175614045781023321195656082764739010895345145033901991421715944228613404446502709747278934807542311190081150601276836171489078163402158054916705981639 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1815452956560270022022002122947967071548442352176674366221369840109527500748873237160247503419748727787860709761359486099227582614449111207344697393967892858404864 rfl
  have hInt13 : (8374205060656175614045781023321195656082764739010895345145033901991421715944228613404446502709747278934807542311190081150601276836171489078163402158054916705981639 : Int) * 1099511627776 < ((1716480325585 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3548742426472867111102694502419509439164967198922859687216844471350008859996989432148193216661389724394695599456618469845804692183888474685212102606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS000G021082F01AtanPositive.lo) = N3.frac (1716480325585) 1099511627776 := root129_rdn_cert (1716480325585 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1716480325587 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (8374205060661054321352745447164162840050665117835723182773142314799335348787752459984388986377030515927012985921750691261521276863424551440416897689036655904975673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1815452986050251849800139351877486615528530514516844211012040790854511192988461297322692684276795804060979447508714673033174267618292176130461403411404597911093247 rfl
  have hInt17 : (8374205060661054321352745447164162840050665117835723182773142314799335348787752459984388986377030515927012985921750691261521276863424551440416897689036655904975673 : Int) * 1099511627776 ≤ (1716480325587 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3548742396982885283324557273489989895184879036582689842426173520605025167757401371985748035804342648121576861709263282911858007180045409762095396588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS000G021082F01AtanPositive.hi) = N3.frac (1716480325587) 1099511627776 := root129_rup_cert (1716480325587 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G021082F01AtanValue.lo = N3.frac (1716480325585) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G021082F01AtanValue.hi = N3.frac (1716480325587) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1716480325585 : Int) * 1099511627776 = (1716480325585 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G021082F01AtanPositive.lo) = q11EdgeS000G021082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1716480325587 : Int) * 1099511627776 = (1716480325587 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G021082F01AtanPositive.hi) = q11EdgeS000G021082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G021082F01 : EV := ⟨⟨((405362799203 : Rat) / 274877906944), ((1621451196817 : Rat) / 1099511627776)⟩, ⟨((1498068086599 : Rat) / 1099511627776), ((187258510825 : Rat) / 137438953472)⟩, ⟨((1716480325585 : Rat) / 1099511627776), ((1716480325587 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G021082F01AtU_exact : edge q11EdgeS000G021082F01U q11EdgeS000G021082Y = q11EdgeS000G021082F01 := by
  refine q11Edge082_exact q11EdgeS000G021082F01U q11EdgeS000G021082Y q11EdgeS000G021082F01LogArgument q11EdgeS000G021082F01AtanArgument q11EdgeS000G021082F01LogValue q11EdgeS000G021082F01AtanValue q11EdgeS000G021082F01
    q11EdgeS000G021082F01LogArgument_exact q11EdgeS000G021082F01AtanArgument_exact q11EdgeS000G021082F01LogValue_exact q11EdgeS000G021082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082F01U = N3.frac (1220864724172070495941) (312584993459824045000) := rfl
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
  have hInt18 : (0 : Int) * 312584993459824045000 ≤ (1220864724172070495941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1220864724172070495941 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G021082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62516998691964809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62516998691964808 rfl
  have hInt22 : (0 : Int) * 62516998691964809 ≤ (2360387157500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2360387157500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G021082F01LogValue.lo = N3.frac (1498068086599) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G021082F01LogValue.hi = N3.frac (187258510825) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1498068086599 : Int) * (1099511627776 : Int) = (1498068086599 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082F01LogValue.lo) = N3.frac (1498068086599) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (187258510825 : Int) * (137438953472 : Int) = (187258510825 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082F01LogValue.hi) = N3.frac (187258510825) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G021082F01AtanValue.lo = N3.frac (1716480325585) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G021082F01AtanValue.hi = N3.frac (1716480325587) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1498068086599 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (398556458823 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082F01LogValue.lo) - (1 : Rat)) = N3.frac (398556458823) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (343690834977361449776494673920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1220864724172070495941 : Int) * (398556458823 : Int) * (343690834977361449776494673920000 : Int) = (486583521167939067382162355137443 : Int) * 312584993459824045000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G021082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082F01LogValue.lo) - (1 : Rat))) = N3.frac (486583521167939067382162355137443) (343690834977361449776494673920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62516998691964809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2148067718608509061103091712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2360387157500000 : Int) * (1716480325585 : Int) * (2148067718608509061103091712 : Int) = (126611191144132896082421875 : Int) * 62516998691964809 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G021082Y * q11EdgeS000G021082F01AtanValue.lo) = N3.frac (126611191144132896082421875) (2148067718608509061103091712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (343690834977361449776494673920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2148067718608509061103091712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (343690834977361449776494673920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((486583521167939067382162355137443 : Int) * 2148067718608509061103091712 + (126611191144132896082421875 : Int) * 343690834977361449776494673920000) * (343690834977361449776494673920000 : Int) = (506841311751000330755349855137443 : Int) * 343690834977361449776494673920000 * 2148067718608509061103091712 := rfl
  have hBridge57 : ((q11EdgeS000G021082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082F01AtanValue.lo)) = N3.frac (506841311751000330755349855137443) (343690834977361449776494673920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((187258510825 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (49819557353 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082F01LogValue.hi) - (1 : Rat)) = N3.frac (49819557353) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (42961354372170181222061834240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1220864724172070495941 : Int) * (49819557353 : Int) * (42961354372170181222061834240000 : Int) = (60822940146144991513291803204173 : Int) * 312584993459824045000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS000G021082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082F01LogValue.hi) - (1 : Rat))) = N3.frac (60822940146144991513291803204173) (42961354372170181222061834240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62516998691964809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2148067718608509061103091712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2360387157500000 : Int) * (1716480325587 : Int) * (2148067718608509061103091712 : Int) = (126611191144280420279765625 : Int) * 62516998691964809 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G021082Y * q11EdgeS000G021082F01AtanValue.hi) = N3.frac (126611191144280420279765625) (2148067718608509061103091712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (42961354372170181222061834240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2148067718608509061103091712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (42961354372170181222061834240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((60822940146144991513291803204173 : Int) * 2148067718608509061103091712 + (126611191144280420279765625 : Int) * 42961354372170181222061834240000) * (42961354372170181222061834240000 : Int) = (63355163969030599918887115704173 : Int) * 42961354372170181222061834240000 * 2148067718608509061103091712 := rfl
  have hBridge77 : ((q11EdgeS000G021082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082F01AtanValue.hi)) = N3.frac (63355163969030599918887115704173) (42961354372170181222061834240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (343690834977361449776494673920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1621451196812 : Int) * 343690834977361449776494673920000 ≤ (506841311751000330755349855137443 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 107136799120395908808065593376768 rfl
  have hInt80 : (506841311751000330755349855137443 : Int) * 1099511627776 < ((1621451196812 : Int)+1) * 343690834977361449776494673920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 236554035856965540968429080543231 rfl
  have hBridge81 : (rdn ((q11EdgeS000G021082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082F01AtanValue.lo))) = N3.frac (1621451196812) 1099511627776 := root129_rdn_cert (1621451196812 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (42961354372170181222061834240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1621451196817 : Int)-1) * 42961354372170181222061834240000 < (63355163969030599918887115704173 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12585143829615562684699926069247 rfl
  have hInt84 : (63355163969030599918887115704173 : Int) * 1099511627776 ≤ (1621451196817 : Int) * 42961354372170181222061834240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30376210542554618537361908170752 rfl
  have hBridge85 : (rup ((q11EdgeS000G021082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082F01AtanValue.hi))) = N3.frac (1621451196817) 1099511627776 := root129_rup_cert (1621451196817 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G021082F01.g.lo = N3.frac (405362799203) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1621451196812 : Int) * 274877906944 = (405362799203 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G021082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082F01AtanValue.lo))) = q11EdgeS000G021082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G021082F01.g.hi = N3.frac (1621451196817) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1621451196817 : Int) * 1099511627776 = (1621451196817 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G021082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082F01AtanValue.hi))) = q11EdgeS000G021082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G021082F01.l.lo = N3.frac (1498068086599) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1498068086599 : Int) * 1099511627776 = (1498068086599 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082F01LogValue.lo) = q11EdgeS000G021082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G021082F01.l.hi = N3.frac (187258510825) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (187258510825 : Int) * 137438953472 = (187258510825 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082F01LogValue.hi) = q11EdgeS000G021082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G021082F01.a.lo = N3.frac (1716480325585) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1716480325585 : Int) * 1099511627776 = (1716480325585 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G021082F01AtanValue.lo = q11EdgeS000G021082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G021082F01.a.hi = N3.frac (1716480325587) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1716480325587 : Int) * 1099511627776 = (1716480325587 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G021082F01AtanValue.hi = q11EdgeS000G021082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G021082F01_exact : edge (q11EdgeS000G021082X + frequencyEdge 1) q11EdgeS000G021082Y = q11EdgeS000G021082F01 := by
  rw [q11EdgeS000G021082F01U_exact]
  exact q11EdgeS000G021082F01AtU_exact

end Li2Lean.P0.Q11Data
end
