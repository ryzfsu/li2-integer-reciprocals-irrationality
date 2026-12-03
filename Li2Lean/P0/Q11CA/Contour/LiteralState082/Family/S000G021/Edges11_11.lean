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
def q11EdgeS000G021082F02U : Rat := ((1533449717631894540941 : Rat) / 312584993459824045000)
def q11EdgeS000G021082F02LogArgument : Rat := ((2351607322193669372604089688265037125165481 : Rat) / 97709378136278240986551522360162025000000)
def q11EdgeS000G021082F02AtanArgument : Rat := ((1533449717631894540941 : Rat) / 11801935787500000000)
theorem q11EdgeS000G021082F02U_exact : q11EdgeS000G021082X + frequencyEdge 2 = q11EdgeS000G021082F02U := by
  have hBridge1 : q11EdgeS000G021082X = N3.frac (751987233982334428441) (312584993459824045000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751987233982334428441 : Int) * 2 + (5 : Int) * 312584993459824045000) * (312584993459824045000 : Int) = (1533449717631894540941 : Int) * 312584993459824045000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G021082X + frequencyEdge 2) = N3.frac (1533449717631894540941) (312584993459824045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G021082F02U = N3.frac (1533449717631894540941) (312584993459824045000) := rfl
  have hInt9 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1533449717631894540941 : Int) * 312584993459824045000 = (1533449717631894540941 : Int) * 312584993459824045000 := rfl
  have hBridge12 : (q11EdgeS000G021082X + frequencyEdge 2) = q11EdgeS000G021082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G021082F02LogArgument_exact : q11EdgeS000G021082F02U ^ 2 + q11EdgeS000G021082Y ^ 2 = q11EdgeS000G021082F02LogArgument := by
  have hBridge1 : q11EdgeS000G021082F02U = N3.frac (1533449717631894540941) (312584993459824045000) := rfl
  have hInt2 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97709378136278240986551522360162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1533449717631894540941 : Int) * (1533449717631894540941 : Int) * (97709378136278240986551522360162025000000 : Int) = (2351468036505337099358933438265037125165481 : Int) * 312584993459824045000 * 312584993459824045000 := rfl
  have hBridge6 : (q11EdgeS000G021082F02U * q11EdgeS000G021082F02U) = N3.frac (2351468036505337099358933438265037125165481) (97709378136278240986551522360162025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F02U ^ 2) = (q11EdgeS000G021082F02U * q11EdgeS000G021082F02U) := pow_two q11EdgeS000G021082F02U
  have hBridge8 : (q11EdgeS000G021082F02U ^ 2) = N3.frac (2351468036505337099358933438265037125165481) (97709378136278240986551522360162025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2351468036505337099358933438265037125165481 : Int) * 3908375125451129639462060894406481 + (5571427533290929806250000000000 : Int) * 97709378136278240986551522360162025000000) * (97709378136278240986551522360162025000000 : Int) = (2351607322193669372604089688265037125165481 : Int) * 97709378136278240986551522360162025000000 * 3908375125451129639462060894406481 := rfl
  have hBridge21 : ((q11EdgeS000G021082F02U ^ 2) + (q11EdgeS000G021082Y ^ 2)) = N3.frac (2351607322193669372604089688265037125165481) (97709378136278240986551522360162025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G021082F02LogArgument = N3.frac (2351607322193669372604089688265037125165481) (97709378136278240986551522360162025000000) := rfl
  have hInt23 : (97709378136278240986551522360162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97709378136278240986551522360162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2351607322193669372604089688265037125165481 : Int) * 97709378136278240986551522360162025000000 = (2351607322193669372604089688265037125165481 : Int) * 97709378136278240986551522360162025000000 := rfl
  have hBridge26 : ((q11EdgeS000G021082F02U ^ 2) + (q11EdgeS000G021082Y ^ 2)) = q11EdgeS000G021082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G021082F02AtanArgument_exact : q11EdgeS000G021082F02U / q11EdgeS000G021082Y = q11EdgeS000G021082F02AtanArgument := by
  have hBridge1 : q11EdgeS000G021082F02U = N3.frac (1533449717631894540941) (312584993459824045000) := rfl
  have hBridge2 : q11EdgeS000G021082Y = N3.frac (2360387157500000) (62516998691964809) := rfl
  have hInt3 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62516998691964809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11801935787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2360387157500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1533449717631894540941 : Int) * 62516998691964809 * (11801935787500000000 : Int) = (1533449717631894540941 : Int) * 312584993459824045000 * (2360387157500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G021082F02U / q11EdgeS000G021082Y) = N3.frac (1533449717631894540941) (11801935787500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G021082F02AtanArgument = N3.frac (1533449717631894540941) (11801935787500000000) := rfl
  have hInt10 : (11801935787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (11801935787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1533449717631894540941 : Int) * 11801935787500000000 = (1533449717631894540941 : Int) * 11801935787500000000 := rfl
  have hBridge13 : (q11EdgeS000G021082F02U / q11EdgeS000G021082Y) = q11EdgeS000G021082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G021082F02LogK : Int := 5
def q11EdgeS000G021082F02LogDown : Rat := ((413474191915 : Rat) / 549755813888)
def q11EdgeS000G021082F02LogUp : Rat := ((826948383831 : Rat) / 1099511627776)
def q11EdgeS000G021082F02LogY : Rat := ((-136281621973 : Rat) / 963230005803)
theorem q11EdgeS000G021082F02LogK_exact : logRed q11EdgeS000G021082F02LogArgument = q11EdgeS000G021082F02LogK := by
  have hBridge1 : q11EdgeS000G021082F02LogArgument = N3.frac (2351607322193669372604089688265037125165481) (97709378136278240986551522360162025000000) := rfl
  have hInt2 : (97709378136278240986551522360162025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (5086799987772953626074275110094276232921 : Int) * 2351607322193669372604089688265037125165481 + (-122425874833606685217805289722359069892937 : Int) * 97709378136278240986551522360162025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G021082F02LogArgument.num = (2351607322193669372604089688265037125165481 : Int) ∧ q11EdgeS000G021082F02LogArgument.den = (97709378136278240986551522360162025000000 : Nat) := N3.canonical hInt2 (5086799987772953626074275110094276232921) (-122425874833606685217805289722359069892937) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 2351607322193669372604089688265037125165481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2351607322193669372604089688265037125165481 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2351607322193669372604089688265037125165481 = 140 := N3.log2 hInt5 hInt6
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
  have hInt21 : (2351607322193669372604089688265037125165481 : Int) * 1 * (1563350050180451855784824357762592400000000 : Int) = (2351607322193669372604089688265037125165481 : Int) * 97709378136278240986551522360162025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS000G021082F02LogArgument / pow2z (4 : Int)) = N3.frac (2351607322193669372604089688265037125165481) (1563350050180451855784824357762592400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1563350050180451855784824357762592400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1563350050180451855784824357762592399999999 rfl
  have hInt41 : (4 : Int) * 1563350050180451855784824357762592400000000 < (2351607322193669372604089688265037125165481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 801421765859200694672971633744741775496442 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G021082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (140 : Int) - 136 = 4 := rfl
  have he : (Nat.log2 q11EdgeS000G021082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G021082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2351607322193669372604089688265037125165481 : Int) - (Nat.log2 97709378136278240986551522360162025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G021082F02LogArgument (4) he hBridge42
theorem q11EdgeS000G021082F02LogDown_exact : rdn (q11EdgeS000G021082F02LogArgument / pow2z q11EdgeS000G021082F02LogK) = q11EdgeS000G021082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G021082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G021082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G021082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082F02LogArgument = N3.frac (2351607322193669372604089688265037125165481) (97709378136278240986551522360162025000000) := rfl
  have hInt10 : (97709378136278240986551522360162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3126700100360903711569648715525184800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2351607322193669372604089688265037125165481 : Int) * 1 * (3126700100360903711569648715525184800000000 : Int) = (2351607322193669372604089688265037125165481 : Int) * 97709378136278240986551522360162025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082F02LogArgument / pow2z q11EdgeS000G021082F02LogK) = N3.frac (2351607322193669372604089688265037125165481) (3126700100360903711569648715525184800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3126700100360903711569648715525184800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (826948383830 : Int) * 3126700100360903711569648715525184800000000 ≤ (2351607322193669372604089688265037125165481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 573778993509835354600374777687683676000256 rfl
  have hInt18 : (2351607322193669372604089688265037125165481 : Int) * 1099511627776 < ((826948383830 : Int)+1) * 3126700100360903711569648715525184800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2552921106851068356969273937837501123999743 rfl
  have hBridge19 : (rdn (q11EdgeS000G021082F02LogArgument / pow2z q11EdgeS000G021082F02LogK)) = N3.frac (826948383830) 1099511627776 := root129_rdn_cert (826948383830 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G021082F02LogDown = N3.frac (413474191915) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (826948383830 : Int) * 549755813888 = (413474191915 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G021082F02LogArgument / pow2z q11EdgeS000G021082F02LogK)) = q11EdgeS000G021082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G021082F02LogUp_exact : rup (q11EdgeS000G021082F02LogArgument / pow2z q11EdgeS000G021082F02LogK) = q11EdgeS000G021082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G021082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G021082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G021082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082F02LogArgument = N3.frac (2351607322193669372604089688265037125165481) (97709378136278240986551522360162025000000) := rfl
  have hInt10 : (97709378136278240986551522360162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3126700100360903711569648715525184800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2351607322193669372604089688265037125165481 : Int) * 1 * (3126700100360903711569648715525184800000000 : Int) = (2351607322193669372604089688265037125165481 : Int) * 97709378136278240986551522360162025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082F02LogArgument / pow2z q11EdgeS000G021082F02LogK) = N3.frac (2351607322193669372604089688265037125165481) (3126700100360903711569648715525184800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3126700100360903711569648715525184800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((826948383831 : Int)-1) * 3126700100360903711569648715525184800000000 < (2351607322193669372604089688265037125165481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 573778993509835354600374777687683676000255 rfl
  have hInt18 : (2351607322193669372604089688265037125165481 : Int) * 1099511627776 ≤ (826948383831 : Int) * 3126700100360903711569648715525184800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2552921106851068356969273937837501123999744 rfl
  have hBridge19 : (rup (q11EdgeS000G021082F02LogArgument / pow2z q11EdgeS000G021082F02LogK)) = N3.frac (826948383831) 1099511627776 := root129_rup_cert (826948383831 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G021082F02LogUp = N3.frac (826948383831) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (826948383831 : Int) * 1099511627776 = (826948383831 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G021082F02LogArgument / pow2z q11EdgeS000G021082F02LogK)) = q11EdgeS000G021082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G021082F02LogY_exact : logCoordinate q11EdgeS000G021082F02LogDown = q11EdgeS000G021082F02LogY := by
  have hBridge1 : q11EdgeS000G021082F02LogDown = N3.frac (413474191915) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((413474191915 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-136281621973 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G021082F02LogDown - (1 : Rat)) = N3.frac (-136281621973) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((413474191915 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (963230005803 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G021082F02LogDown + (1 : Rat)) = N3.frac (963230005803) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (963230005803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (963230005803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-136281621973 : Int) * 549755813888 * (963230005803 : Int) = (-136281621973 : Int) * 549755813888 * (963230005803 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G021082F02LogDown - (1 : Rat)) / (q11EdgeS000G021082F02LogDown + (1 : Rat))) = N3.frac (-136281621973) (963230005803) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G021082F02LogDown = ((q11EdgeS000G021082F02LogDown - (1 : Rat)) / (q11EdgeS000G021082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G021082F02LogDown = N3.frac (-136281621973) (963230005803) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G021082F02LogY = N3.frac (-136281621973) (963230005803) := rfl
  have hInt23 : (963230005803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (963230005803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-136281621973 : Int) * 963230005803 = (-136281621973 : Int) * 963230005803 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G021082F02LogDown = q11EdgeS000G021082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G021082F02LogH0 : Rat := ((4230030715087655880249136086843458289431221790394132100137151674403466252376556046045276398484868025218843482547124583636 : Rat) / 4201653258487326510677316766382957803997224184351899253424962422151052531045711120051783712327031982416532951113887890855)
def q11EdgeS000G021082F02LogH1 : Rat := ((1527913895858393709250431212699893041054013160596941759050791900923009170528682295500166248503189 : Rat) / 4528560806361390345461035046923869234226019963812354692743839170891860234580754080654422393776095)
def q11EdgeS000G021082F02LogH2 : Rat := ((990359312084881496172250436004590245553550749544185848486500031125585056 : Rat) / 4880903233860791946973859128580778120093120963591959186553942118728682455)
def q11EdgeS000G021082F02LogH3 : Rat := ((1068781183797036311533504385094770224021359105679 : Rat) / 7364923284851708180159737505171894382889699039893)
def q11EdgeS000G021082F02LogH4 : Rat := ((128062797645185760964660 : Rat) / 1133992498319080172269211)
def q11EdgeS000G021082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G021082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G021082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G021082F02LogP1 : Rat := ((18572680487591676412729 : Rat) / 927812044079247413674809)
def q11EdgeS000G021082F02LogP2 : Rat := ((344944460494168591099970194415425857953227441 : Rat) / 860835189138511345732956331773338304493601186481)
def q11EdgeS000G021082F02LogP3 : Rat := ((6406543250722882870186628226706350604653680932948276493558724496489 : Rat) / 798693256449947773141176948313218237833419794042320594163372346701057129)
def q11EdgeS000G021082F02LogP4 : Rat := ((118986680825613035856082645887177717725953659336736860239991085861962211095326428275408481 : Rat) / 741037222859136601984533007678451329236985084987476222448991864327758947476850667743450937163361)
def q11EdgeS000G021082F02LogP5 : Rat := ((2209901605253161893330526706605742632943089659911851663089779560353831689251287281259923939962272251085222954649 : Rat) / 687543260479744338110833652680847640654091230166674423287721123624717686898389092372110062017150688031796301091363473049)
def q11EdgeS000G021082F02LogP6 : Rat := ((41043796423382923245592098256139337993078741176907100192692503960083982097173172812133514061262748418140350156975732529130886573327121 : Rat) / 637910917898622040122604927595560000432381117724317130751944891608588260621222267355185692249222143719447235604638731921039664180990366121722641)
theorem q11EdgeS000G021082F02LogH6_exact : hsum (q11EdgeS000G021082F02LogY ^ 2) 6 0 = q11EdgeS000G021082F02LogH6 := by
  have hBridge1 : q11EdgeS000G021082F02LogY = N3.frac (-136281621973) (963230005803) := rfl
  have hInt2 : (963230005803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963230005803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927812044079247413674809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136281621973 : Int) * (-136281621973 : Int) * (927812044079247413674809 : Int) = (18572680487591676412729 : Int) * 963230005803 * 963230005803 := rfl
  have hBridge6 : (q11EdgeS000G021082F02LogY * q11EdgeS000G021082F02LogY) = N3.frac (18572680487591676412729) (927812044079247413674809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F02LogY ^ 2) = (q11EdgeS000G021082F02LogY * q11EdgeS000G021082F02LogY) := pow_two q11EdgeS000G021082F02LogY
  have hBridge8 : (q11EdgeS000G021082F02LogY ^ 2) = N3.frac (18572680487591676412729) (927812044079247413674809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G021082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G021082F02LogH5_exact : hsum (q11EdgeS000G021082F02LogY ^ 2) 5 1 = q11EdgeS000G021082F02LogH5 := by
  have hBridge1 : q11EdgeS000G021082F02LogY = N3.frac (-136281621973) (963230005803) := rfl
  have hInt2 : (963230005803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963230005803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927812044079247413674809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136281621973 : Int) * (-136281621973 : Int) * (927812044079247413674809 : Int) = (18572680487591676412729 : Int) * 963230005803 * 963230005803 := rfl
  have hBridge6 : (q11EdgeS000G021082F02LogY * q11EdgeS000G021082F02LogY) = N3.frac (18572680487591676412729) (927812044079247413674809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F02LogY ^ 2) = (q11EdgeS000G021082F02LogY * q11EdgeS000G021082F02LogY) := pow_two q11EdgeS000G021082F02LogY
  have hBridge8 : (q11EdgeS000G021082F02LogY ^ 2) = N3.frac (18572680487591676412729) (927812044079247413674809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (927812044079247413674809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18572680487591676412729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 927812044079247413674809 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G021082F02LogY ^ 2) * q11EdgeS000G021082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G021082F02LogY ^ 2) * q11EdgeS000G021082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G021082F02LogY ^ 2) * q11EdgeS000G021082F02LogH6)) = q11EdgeS000G021082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082F02LogY ^ 2) 5 0 q11EdgeS000G021082F02LogH6 q11EdgeS000G021082F02LogH5 q11EdgeS000G021082F02LogH6_exact hBridge32
theorem q11EdgeS000G021082F02LogH4_exact : hsum (q11EdgeS000G021082F02LogY ^ 2) 4 2 = q11EdgeS000G021082F02LogH4 := by
  have hBridge1 : q11EdgeS000G021082F02LogY = N3.frac (-136281621973) (963230005803) := rfl
  have hInt2 : (963230005803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963230005803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927812044079247413674809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136281621973 : Int) * (-136281621973 : Int) * (927812044079247413674809 : Int) = (18572680487591676412729 : Int) * 963230005803 * 963230005803 := rfl
  have hBridge6 : (q11EdgeS000G021082F02LogY * q11EdgeS000G021082F02LogY) = N3.frac (18572680487591676412729) (927812044079247413674809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F02LogY ^ 2) = (q11EdgeS000G021082F02LogY * q11EdgeS000G021082F02LogY) := pow_two q11EdgeS000G021082F02LogY
  have hBridge8 : (q11EdgeS000G021082F02LogY ^ 2) = N3.frac (18572680487591676412729) (927812044079247413674809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082F02LogH4 = N3.frac (128062797645185760964660) (1133992498319080172269211) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (927812044079247413674809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10205932484871721550422899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18572680487591676412729 : Int) * (1 : Int) * (10205932484871721550422899 : Int) = (18572680487591676412729 : Int) * 927812044079247413674809 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G021082F02LogY ^ 2) * q11EdgeS000G021082F02LogH5) = N3.frac (18572680487591676412729) (10205932484871721550422899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10205932484871721550422899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1133992498319080172269211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10205932484871721550422899 + (18572680487591676412729 : Int) * 9) * (1133992498319080172269211 : Int) = (128062797645185760964660 : Int) * 9 * 10205932484871721550422899 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G021082F02LogY ^ 2) * q11EdgeS000G021082F02LogH5)) = N3.frac (128062797645185760964660) (1133992498319080172269211) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1133992498319080172269211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1133992498319080172269211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (128062797645185760964660 : Int) * 1133992498319080172269211 = (128062797645185760964660 : Int) * 1133992498319080172269211 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G021082F02LogY ^ 2) * q11EdgeS000G021082F02LogH5)) = q11EdgeS000G021082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082F02LogY ^ 2) 4 1 q11EdgeS000G021082F02LogH5 q11EdgeS000G021082F02LogH4 q11EdgeS000G021082F02LogH5_exact hBridge32
theorem q11EdgeS000G021082F02LogH3_exact : hsum (q11EdgeS000G021082F02LogY ^ 2) 3 3 = q11EdgeS000G021082F02LogH3 := by
  have hBridge1 : q11EdgeS000G021082F02LogY = N3.frac (-136281621973) (963230005803) := rfl
  have hInt2 : (963230005803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963230005803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927812044079247413674809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136281621973 : Int) * (-136281621973 : Int) * (927812044079247413674809 : Int) = (18572680487591676412729 : Int) * 963230005803 * 963230005803 := rfl
  have hBridge6 : (q11EdgeS000G021082F02LogY * q11EdgeS000G021082F02LogY) = N3.frac (18572680487591676412729) (927812044079247413674809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F02LogY ^ 2) = (q11EdgeS000G021082F02LogY * q11EdgeS000G021082F02LogY) := pow_two q11EdgeS000G021082F02LogY
  have hBridge8 : (q11EdgeS000G021082F02LogY ^ 2) = N3.frac (18572680487591676412729) (927812044079247413674809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082F02LogH3 = N3.frac (1068781183797036311533504385094770224021359105679) (7364923284851708180159737505171894382889699039893) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082F02LogH4 = N3.frac (128062797645185760964660) (1133992498319080172269211) := rfl
  have hInt19 : (927812044079247413674809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1133992498319080172269211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1052131897835958311451391072167413483269957005699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18572680487591676412729 : Int) * (128062797645185760964660 : Int) * (1052131897835958311451391072167413483269957005699 : Int) = (2378469423011142868873330418193820107343157140 : Int) * 927812044079247413674809 * 1133992498319080172269211 := rfl
  have hBridge23 : ((q11EdgeS000G021082F02LogY ^ 2) * q11EdgeS000G021082F02LogH4) = N3.frac (2378469423011142868873330418193820107343157140) (1052131897835958311451391072167413483269957005699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1052131897835958311451391072167413483269957005699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7364923284851708180159737505171894382889699039893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1052131897835958311451391072167413483269957005699 + (2378469423011142868873330418193820107343157140 : Int) * 7) * (7364923284851708180159737505171894382889699039893 : Int) = (1068781183797036311533504385094770224021359105679 : Int) * 7 * 1052131897835958311451391072167413483269957005699 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G021082F02LogY ^ 2) * q11EdgeS000G021082F02LogH4)) = N3.frac (1068781183797036311533504385094770224021359105679) (7364923284851708180159737505171894382889699039893) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7364923284851708180159737505171894382889699039893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7364923284851708180159737505171894382889699039893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1068781183797036311533504385094770224021359105679 : Int) * 7364923284851708180159737505171894382889699039893 = (1068781183797036311533504385094770224021359105679 : Int) * 7364923284851708180159737505171894382889699039893 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G021082F02LogY ^ 2) * q11EdgeS000G021082F02LogH4)) = q11EdgeS000G021082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082F02LogY ^ 2) 3 2 q11EdgeS000G021082F02LogH4 q11EdgeS000G021082F02LogH3 q11EdgeS000G021082F02LogH4_exact hBridge32
theorem q11EdgeS000G021082F02LogH2_exact : hsum (q11EdgeS000G021082F02LogY ^ 2) 2 4 = q11EdgeS000G021082F02LogH2 := by
  have hBridge1 : q11EdgeS000G021082F02LogY = N3.frac (-136281621973) (963230005803) := rfl
  have hInt2 : (963230005803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963230005803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927812044079247413674809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136281621973 : Int) * (-136281621973 : Int) * (927812044079247413674809 : Int) = (18572680487591676412729 : Int) * 963230005803 * 963230005803 := rfl
  have hBridge6 : (q11EdgeS000G021082F02LogY * q11EdgeS000G021082F02LogY) = N3.frac (18572680487591676412729) (927812044079247413674809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F02LogY ^ 2) = (q11EdgeS000G021082F02LogY * q11EdgeS000G021082F02LogY) := pow_two q11EdgeS000G021082F02LogY
  have hBridge8 : (q11EdgeS000G021082F02LogY ^ 2) = N3.frac (18572680487591676412729) (927812044079247413674809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082F02LogH2 = N3.frac (990359312084881496172250436004590245553550749544185848486500031125585056) (4880903233860791946973859128580778120093120963591959186553942118728682455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082F02LogH3 = N3.frac (1068781183797036311533504385094770224021359105679) (7364923284851708180159737505171894382889699039893) := rfl
  have hInt19 : (927812044079247413674809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7364923284851708180159737505171894382889699039893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (976180646772158389394771825716155624018624192718391837310788423745736491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18572680487591676412729 : Int) * (1068781183797036311533504385094770224021359105679 : Int) * (976180646772158389394771825716155624018624192718391837310788423745736491 : Int) = (2835733062544621355495722057686924306985311365158802235142321475969713 : Int) * 927812044079247413674809 * 7364923284851708180159737505171894382889699039893 := rfl
  have hBridge23 : ((q11EdgeS000G021082F02LogY ^ 2) * q11EdgeS000G021082F02LogH3) = N3.frac (2835733062544621355495722057686924306985311365158802235142321475969713) (976180646772158389394771825716155624018624192718391837310788423745736491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (976180646772158389394771825716155624018624192718391837310788423745736491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4880903233860791946973859128580778120093120963591959186553942118728682455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 976180646772158389394771825716155624018624192718391837310788423745736491 + (2835733062544621355495722057686924306985311365158802235142321475969713 : Int) * 5) * (4880903233860791946973859128580778120093120963591959186553942118728682455 : Int) = (990359312084881496172250436004590245553550749544185848486500031125585056 : Int) * 5 * 976180646772158389394771825716155624018624192718391837310788423745736491 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G021082F02LogY ^ 2) * q11EdgeS000G021082F02LogH3)) = N3.frac (990359312084881496172250436004590245553550749544185848486500031125585056) (4880903233860791946973859128580778120093120963591959186553942118728682455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4880903233860791946973859128580778120093120963591959186553942118728682455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4880903233860791946973859128580778120093120963591959186553942118728682455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (990359312084881496172250436004590245553550749544185848486500031125585056 : Int) * 4880903233860791946973859128580778120093120963591959186553942118728682455 = (990359312084881496172250436004590245553550749544185848486500031125585056 : Int) * 4880903233860791946973859128580778120093120963591959186553942118728682455 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G021082F02LogY ^ 2) * q11EdgeS000G021082F02LogH3)) = q11EdgeS000G021082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082F02LogY ^ 2) 2 3 q11EdgeS000G021082F02LogH3 q11EdgeS000G021082F02LogH2 q11EdgeS000G021082F02LogH3_exact hBridge32
theorem q11EdgeS000G021082F02LogH1_exact : hsum (q11EdgeS000G021082F02LogY ^ 2) 1 5 = q11EdgeS000G021082F02LogH1 := by
  have hBridge1 : q11EdgeS000G021082F02LogY = N3.frac (-136281621973) (963230005803) := rfl
  have hInt2 : (963230005803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963230005803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927812044079247413674809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136281621973 : Int) * (-136281621973 : Int) * (927812044079247413674809 : Int) = (18572680487591676412729 : Int) * 963230005803 * 963230005803 := rfl
  have hBridge6 : (q11EdgeS000G021082F02LogY * q11EdgeS000G021082F02LogY) = N3.frac (18572680487591676412729) (927812044079247413674809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F02LogY ^ 2) = (q11EdgeS000G021082F02LogY * q11EdgeS000G021082F02LogY) := pow_two q11EdgeS000G021082F02LogY
  have hBridge8 : (q11EdgeS000G021082F02LogY ^ 2) = N3.frac (18572680487591676412729) (927812044079247413674809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082F02LogH1 = N3.frac (1527913895858393709250431212699893041054013160596941759050791900923009170528682295500166248503189) (4528560806361390345461035046923869234226019963812354692743839170891860234580754080654422393776095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082F02LogH2 = N3.frac (990359312084881496172250436004590245553550749544185848486500031125585056) (4880903233860791946973859128580778120093120963591959186553942118728682455) := rfl
  have hInt19 : (927812044079247413674809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4880903233860791946973859128580778120093120963591959186553942118728682455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4528560806361390345461035046923869234226019963812354692743839170891860234580754080654422393776095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18572680487591676412729 : Int) * (990359312084881496172250436004590245553550749544185848486500031125585056 : Int) * (4528560806361390345461035046923869234226019963812354692743839170891860234580754080654422393776095 : Int) = (18393627071263594096752863725269962978673172659490194802845510625722425668430935282025450577824 : Int) * 927812044079247413674809 * 4880903233860791946973859128580778120093120963591959186553942118728682455 := rfl
  have hBridge23 : ((q11EdgeS000G021082F02LogY ^ 2) * q11EdgeS000G021082F02LogH2) = N3.frac (18393627071263594096752863725269962978673172659490194802845510625722425668430935282025450577824) (4528560806361390345461035046923869234226019963812354692743839170891860234580754080654422393776095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4528560806361390345461035046923869234226019963812354692743839170891860234580754080654422393776095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4528560806361390345461035046923869234226019963812354692743839170891860234580754080654422393776095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4528560806361390345461035046923869234226019963812354692743839170891860234580754080654422393776095 + (18393627071263594096752863725269962978673172659490194802845510625722425668430935282025450577824 : Int) * 3) * (4528560806361390345461035046923869234226019963812354692743839170891860234580754080654422393776095 : Int) = (1527913895858393709250431212699893041054013160596941759050791900923009170528682295500166248503189 : Int) * 3 * 4528560806361390345461035046923869234226019963812354692743839170891860234580754080654422393776095 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G021082F02LogY ^ 2) * q11EdgeS000G021082F02LogH2)) = N3.frac (1527913895858393709250431212699893041054013160596941759050791900923009170528682295500166248503189) (4528560806361390345461035046923869234226019963812354692743839170891860234580754080654422393776095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4528560806361390345461035046923869234226019963812354692743839170891860234580754080654422393776095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4528560806361390345461035046923869234226019963812354692743839170891860234580754080654422393776095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1527913895858393709250431212699893041054013160596941759050791900923009170528682295500166248503189 : Int) * 4528560806361390345461035046923869234226019963812354692743839170891860234580754080654422393776095 = (1527913895858393709250431212699893041054013160596941759050791900923009170528682295500166248503189 : Int) * 4528560806361390345461035046923869234226019963812354692743839170891860234580754080654422393776095 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G021082F02LogY ^ 2) * q11EdgeS000G021082F02LogH2)) = q11EdgeS000G021082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082F02LogY ^ 2) 1 4 q11EdgeS000G021082F02LogH2 q11EdgeS000G021082F02LogH1 q11EdgeS000G021082F02LogH2_exact hBridge32
theorem q11EdgeS000G021082F02LogH0_exact : hsum (q11EdgeS000G021082F02LogY ^ 2) 0 6 = q11EdgeS000G021082F02LogH0 := by
  have hBridge1 : q11EdgeS000G021082F02LogY = N3.frac (-136281621973) (963230005803) := rfl
  have hInt2 : (963230005803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963230005803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927812044079247413674809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136281621973 : Int) * (-136281621973 : Int) * (927812044079247413674809 : Int) = (18572680487591676412729 : Int) * 963230005803 * 963230005803 := rfl
  have hBridge6 : (q11EdgeS000G021082F02LogY * q11EdgeS000G021082F02LogY) = N3.frac (18572680487591676412729) (927812044079247413674809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F02LogY ^ 2) = (q11EdgeS000G021082F02LogY * q11EdgeS000G021082F02LogY) := pow_two q11EdgeS000G021082F02LogY
  have hBridge8 : (q11EdgeS000G021082F02LogY ^ 2) = N3.frac (18572680487591676412729) (927812044079247413674809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082F02LogH0 = N3.frac (4230030715087655880249136086843458289431221790394132100137151674403466252376556046045276398484868025218843482547124583636) (4201653258487326510677316766382957803997224184351899253424962422151052531045711120051783712327031982416532951113887890855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082F02LogH1 = N3.frac (1527913895858393709250431212699893041054013160596941759050791900923009170528682295500166248503189) (4528560806361390345461035046923869234226019963812354692743839170891860234580754080654422393776095) := rfl
  have hInt19 : (927812044079247413674809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4528560806361390345461035046923869234226019963812354692743839170891860234580754080654422393776095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4201653258487326510677316766382957803997224184351899253424962422151052531045711120051783712327031982416532951113887890855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18572680487591676412729 : Int) * (1527913895858393709250431212699893041054013160596941759050791900923009170528682295500166248503189 : Int) * (4201653258487326510677316766382957803997224184351899253424962422151052531045711120051783712327031982416532951113887890855 : Int) = (28377456600329369571819320460500485433997606042232846712189252252413721330844925993492686157836042802310531433236692781 : Int) * 927812044079247413674809 * 4528560806361390345461035046923869234226019963812354692743839170891860234580754080654422393776095 := rfl
  have hBridge23 : ((q11EdgeS000G021082F02LogY ^ 2) * q11EdgeS000G021082F02LogH1) = N3.frac (28377456600329369571819320460500485433997606042232846712189252252413721330844925993492686157836042802310531433236692781) (4201653258487326510677316766382957803997224184351899253424962422151052531045711120051783712327031982416532951113887890855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4201653258487326510677316766382957803997224184351899253424962422151052531045711120051783712327031982416532951113887890855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4201653258487326510677316766382957803997224184351899253424962422151052531045711120051783712327031982416532951113887890855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4201653258487326510677316766382957803997224184351899253424962422151052531045711120051783712327031982416532951113887890855 + (28377456600329369571819320460500485433997606042232846712189252252413721330844925993492686157836042802310531433236692781 : Int) * 1) * (4201653258487326510677316766382957803997224184351899253424962422151052531045711120051783712327031982416532951113887890855 : Int) = (4230030715087655880249136086843458289431221790394132100137151674403466252376556046045276398484868025218843482547124583636 : Int) * 1 * 4201653258487326510677316766382957803997224184351899253424962422151052531045711120051783712327031982416532951113887890855 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G021082F02LogY ^ 2) * q11EdgeS000G021082F02LogH1)) = N3.frac (4230030715087655880249136086843458289431221790394132100137151674403466252376556046045276398484868025218843482547124583636) (4201653258487326510677316766382957803997224184351899253424962422151052531045711120051783712327031982416532951113887890855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4201653258487326510677316766382957803997224184351899253424962422151052531045711120051783712327031982416532951113887890855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4201653258487326510677316766382957803997224184351899253424962422151052531045711120051783712327031982416532951113887890855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4230030715087655880249136086843458289431221790394132100137151674403466252376556046045276398484868025218843482547124583636 : Int) * 4201653258487326510677316766382957803997224184351899253424962422151052531045711120051783712327031982416532951113887890855 = (4230030715087655880249136086843458289431221790394132100137151674403466252376556046045276398484868025218843482547124583636 : Int) * 4201653258487326510677316766382957803997224184351899253424962422151052531045711120051783712327031982416532951113887890855 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G021082F02LogY ^ 2) * q11EdgeS000G021082F02LogH1)) = q11EdgeS000G021082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082F02LogY ^ 2) 0 5 q11EdgeS000G021082F02LogH1 q11EdgeS000G021082F02LogH0 q11EdgeS000G021082F02LogH1_exact hBridge32
theorem q11EdgeS000G021082F02LogP0_exact : (q11EdgeS000G021082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G021082F02LogP0 := by
  have hBridge1 : q11EdgeS000G021082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G021082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G021082F02LogP1_exact : (q11EdgeS000G021082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G021082F02LogP1 := by
  have hBridge1 : q11EdgeS000G021082F02LogP1 = N3.frac (18572680487591676412729) (927812044079247413674809) := rfl
  have hBridge2 : q11EdgeS000G021082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G021082F02LogY = N3.frac (-136281621973) (963230005803) := rfl
  have hInt4 : (963230005803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (963230005803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927812044079247413674809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136281621973 : Int) * (-136281621973 : Int) * (927812044079247413674809 : Int) = (18572680487591676412729 : Int) * 963230005803 * 963230005803 := rfl
  have hBridge8 : (q11EdgeS000G021082F02LogY * q11EdgeS000G021082F02LogY) = N3.frac (18572680487591676412729) (927812044079247413674809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082F02LogY ^ 2) = (q11EdgeS000G021082F02LogY * q11EdgeS000G021082F02LogY) := pow_two q11EdgeS000G021082F02LogY
  have hBridge10 : (q11EdgeS000G021082F02LogY ^ 2) = N3.frac (18572680487591676412729) (927812044079247413674809) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927812044079247413674809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (927812044079247413674809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (18572680487591676412729 : Int) * (927812044079247413674809 : Int) = (18572680487591676412729 : Int) * 1 * 927812044079247413674809 := rfl
  have hBridge15 : (q11EdgeS000G021082F02LogP0 * (q11EdgeS000G021082F02LogY ^ 2)) = N3.frac (18572680487591676412729) (927812044079247413674809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (927812044079247413674809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (927812044079247413674809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18572680487591676412729 : Int) * 927812044079247413674809 = (18572680487591676412729 : Int) * 927812044079247413674809 := rfl
  have hBridge19 : (q11EdgeS000G021082F02LogP0 * (q11EdgeS000G021082F02LogY ^ 2)) = q11EdgeS000G021082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082F02LogY ^ 2) 0 q11EdgeS000G021082F02LogP0 q11EdgeS000G021082F02LogP1 q11EdgeS000G021082F02LogP0_exact hBridge19
theorem q11EdgeS000G021082F02LogP2_exact : (q11EdgeS000G021082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G021082F02LogP2 := by
  have hBridge1 : q11EdgeS000G021082F02LogP2 = N3.frac (344944460494168591099970194415425857953227441) (860835189138511345732956331773338304493601186481) := rfl
  have hBridge2 : q11EdgeS000G021082F02LogP1 = N3.frac (18572680487591676412729) (927812044079247413674809) := rfl
  have hBridge3 : q11EdgeS000G021082F02LogY = N3.frac (-136281621973) (963230005803) := rfl
  have hInt4 : (963230005803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (963230005803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927812044079247413674809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136281621973 : Int) * (-136281621973 : Int) * (927812044079247413674809 : Int) = (18572680487591676412729 : Int) * 963230005803 * 963230005803 := rfl
  have hBridge8 : (q11EdgeS000G021082F02LogY * q11EdgeS000G021082F02LogY) = N3.frac (18572680487591676412729) (927812044079247413674809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082F02LogY ^ 2) = (q11EdgeS000G021082F02LogY * q11EdgeS000G021082F02LogY) := pow_two q11EdgeS000G021082F02LogY
  have hBridge10 : (q11EdgeS000G021082F02LogY ^ 2) = N3.frac (18572680487591676412729) (927812044079247413674809) := hBridge9.trans hBridge8
  have hInt11 : (927812044079247413674809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927812044079247413674809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (860835189138511345732956331773338304493601186481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18572680487591676412729 : Int) * (18572680487591676412729 : Int) * (860835189138511345732956331773338304493601186481 : Int) = (344944460494168591099970194415425857953227441 : Int) * 927812044079247413674809 * 927812044079247413674809 := rfl
  have hBridge15 : (q11EdgeS000G021082F02LogP1 * (q11EdgeS000G021082F02LogY ^ 2)) = N3.frac (344944460494168591099970194415425857953227441) (860835189138511345732956331773338304493601186481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (860835189138511345732956331773338304493601186481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (860835189138511345732956331773338304493601186481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (344944460494168591099970194415425857953227441 : Int) * 860835189138511345732956331773338304493601186481 = (344944460494168591099970194415425857953227441 : Int) * 860835189138511345732956331773338304493601186481 := rfl
  have hBridge19 : (q11EdgeS000G021082F02LogP1 * (q11EdgeS000G021082F02LogY ^ 2)) = q11EdgeS000G021082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082F02LogY ^ 2) 1 q11EdgeS000G021082F02LogP1 q11EdgeS000G021082F02LogP2 q11EdgeS000G021082F02LogP1_exact hBridge19
theorem q11EdgeS000G021082F02LogP3_exact : (q11EdgeS000G021082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G021082F02LogP3 := by
  have hBridge1 : q11EdgeS000G021082F02LogP3 = N3.frac (6406543250722882870186628226706350604653680932948276493558724496489) (798693256449947773141176948313218237833419794042320594163372346701057129) := rfl
  have hBridge2 : q11EdgeS000G021082F02LogP2 = N3.frac (344944460494168591099970194415425857953227441) (860835189138511345732956331773338304493601186481) := rfl
  have hBridge3 : q11EdgeS000G021082F02LogY = N3.frac (-136281621973) (963230005803) := rfl
  have hInt4 : (963230005803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (963230005803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927812044079247413674809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136281621973 : Int) * (-136281621973 : Int) * (927812044079247413674809 : Int) = (18572680487591676412729 : Int) * 963230005803 * 963230005803 := rfl
  have hBridge8 : (q11EdgeS000G021082F02LogY * q11EdgeS000G021082F02LogY) = N3.frac (18572680487591676412729) (927812044079247413674809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082F02LogY ^ 2) = (q11EdgeS000G021082F02LogY * q11EdgeS000G021082F02LogY) := pow_two q11EdgeS000G021082F02LogY
  have hBridge10 : (q11EdgeS000G021082F02LogY ^ 2) = N3.frac (18572680487591676412729) (927812044079247413674809) := hBridge9.trans hBridge8
  have hInt11 : (860835189138511345732956331773338304493601186481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927812044079247413674809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (798693256449947773141176948313218237833419794042320594163372346701057129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (344944460494168591099970194415425857953227441 : Int) * (18572680487591676412729 : Int) * (798693256449947773141176948313218237833419794042320594163372346701057129 : Int) = (6406543250722882870186628226706350604653680932948276493558724496489 : Int) * 860835189138511345732956331773338304493601186481 * 927812044079247413674809 := rfl
  have hBridge15 : (q11EdgeS000G021082F02LogP2 * (q11EdgeS000G021082F02LogY ^ 2)) = N3.frac (6406543250722882870186628226706350604653680932948276493558724496489) (798693256449947773141176948313218237833419794042320594163372346701057129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (798693256449947773141176948313218237833419794042320594163372346701057129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (798693256449947773141176948313218237833419794042320594163372346701057129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6406543250722882870186628226706350604653680932948276493558724496489 : Int) * 798693256449947773141176948313218237833419794042320594163372346701057129 = (6406543250722882870186628226706350604653680932948276493558724496489 : Int) * 798693256449947773141176948313218237833419794042320594163372346701057129 := rfl
  have hBridge19 : (q11EdgeS000G021082F02LogP2 * (q11EdgeS000G021082F02LogY ^ 2)) = q11EdgeS000G021082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082F02LogY ^ 2) 2 q11EdgeS000G021082F02LogP2 q11EdgeS000G021082F02LogP3 q11EdgeS000G021082F02LogP2_exact hBridge19
theorem q11EdgeS000G021082F02LogP4_exact : (q11EdgeS000G021082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G021082F02LogP4 := by
  have hBridge1 : q11EdgeS000G021082F02LogP4 = N3.frac (118986680825613035856082645887177717725953659336736860239991085861962211095326428275408481) (741037222859136601984533007678451329236985084987476222448991864327758947476850667743450937163361) := rfl
  have hBridge2 : q11EdgeS000G021082F02LogP3 = N3.frac (6406543250722882870186628226706350604653680932948276493558724496489) (798693256449947773141176948313218237833419794042320594163372346701057129) := rfl
  have hBridge3 : q11EdgeS000G021082F02LogY = N3.frac (-136281621973) (963230005803) := rfl
  have hInt4 : (963230005803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (963230005803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927812044079247413674809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136281621973 : Int) * (-136281621973 : Int) * (927812044079247413674809 : Int) = (18572680487591676412729 : Int) * 963230005803 * 963230005803 := rfl
  have hBridge8 : (q11EdgeS000G021082F02LogY * q11EdgeS000G021082F02LogY) = N3.frac (18572680487591676412729) (927812044079247413674809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082F02LogY ^ 2) = (q11EdgeS000G021082F02LogY * q11EdgeS000G021082F02LogY) := pow_two q11EdgeS000G021082F02LogY
  have hBridge10 : (q11EdgeS000G021082F02LogY ^ 2) = N3.frac (18572680487591676412729) (927812044079247413674809) := hBridge9.trans hBridge8
  have hInt11 : (798693256449947773141176948313218237833419794042320594163372346701057129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927812044079247413674809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (741037222859136601984533007678451329236985084987476222448991864327758947476850667743450937163361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6406543250722882870186628226706350604653680932948276493558724496489 : Int) * (18572680487591676412729 : Int) * (741037222859136601984533007678451329236985084987476222448991864327758947476850667743450937163361 : Int) = (118986680825613035856082645887177717725953659336736860239991085861962211095326428275408481 : Int) * 798693256449947773141176948313218237833419794042320594163372346701057129 * 927812044079247413674809 := rfl
  have hBridge15 : (q11EdgeS000G021082F02LogP3 * (q11EdgeS000G021082F02LogY ^ 2)) = N3.frac (118986680825613035856082645887177717725953659336736860239991085861962211095326428275408481) (741037222859136601984533007678451329236985084987476222448991864327758947476850667743450937163361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (741037222859136601984533007678451329236985084987476222448991864327758947476850667743450937163361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (741037222859136601984533007678451329236985084987476222448991864327758947476850667743450937163361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (118986680825613035856082645887177717725953659336736860239991085861962211095326428275408481 : Int) * 741037222859136601984533007678451329236985084987476222448991864327758947476850667743450937163361 = (118986680825613035856082645887177717725953659336736860239991085861962211095326428275408481 : Int) * 741037222859136601984533007678451329236985084987476222448991864327758947476850667743450937163361 := rfl
  have hBridge19 : (q11EdgeS000G021082F02LogP3 * (q11EdgeS000G021082F02LogY ^ 2)) = q11EdgeS000G021082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082F02LogY ^ 2) 3 q11EdgeS000G021082F02LogP3 q11EdgeS000G021082F02LogP4 q11EdgeS000G021082F02LogP3_exact hBridge19
theorem q11EdgeS000G021082F02LogP5_exact : (q11EdgeS000G021082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G021082F02LogP5 := by
  have hBridge1 : q11EdgeS000G021082F02LogP5 = N3.frac (2209901605253161893330526706605742632943089659911851663089779560353831689251287281259923939962272251085222954649) (687543260479744338110833652680847640654091230166674423287721123624717686898389092372110062017150688031796301091363473049) := rfl
  have hBridge2 : q11EdgeS000G021082F02LogP4 = N3.frac (118986680825613035856082645887177717725953659336736860239991085861962211095326428275408481) (741037222859136601984533007678451329236985084987476222448991864327758947476850667743450937163361) := rfl
  have hBridge3 : q11EdgeS000G021082F02LogY = N3.frac (-136281621973) (963230005803) := rfl
  have hInt4 : (963230005803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (963230005803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927812044079247413674809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136281621973 : Int) * (-136281621973 : Int) * (927812044079247413674809 : Int) = (18572680487591676412729 : Int) * 963230005803 * 963230005803 := rfl
  have hBridge8 : (q11EdgeS000G021082F02LogY * q11EdgeS000G021082F02LogY) = N3.frac (18572680487591676412729) (927812044079247413674809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082F02LogY ^ 2) = (q11EdgeS000G021082F02LogY * q11EdgeS000G021082F02LogY) := pow_two q11EdgeS000G021082F02LogY
  have hBridge10 : (q11EdgeS000G021082F02LogY ^ 2) = N3.frac (18572680487591676412729) (927812044079247413674809) := hBridge9.trans hBridge8
  have hInt11 : (741037222859136601984533007678451329236985084987476222448991864327758947476850667743450937163361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927812044079247413674809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (687543260479744338110833652680847640654091230166674423287721123624717686898389092372110062017150688031796301091363473049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (118986680825613035856082645887177717725953659336736860239991085861962211095326428275408481 : Int) * (18572680487591676412729 : Int) * (687543260479744338110833652680847640654091230166674423287721123624717686898389092372110062017150688031796301091363473049 : Int) = (2209901605253161893330526706605742632943089659911851663089779560353831689251287281259923939962272251085222954649 : Int) * 741037222859136601984533007678451329236985084987476222448991864327758947476850667743450937163361 * 927812044079247413674809 := rfl
  have hBridge15 : (q11EdgeS000G021082F02LogP4 * (q11EdgeS000G021082F02LogY ^ 2)) = N3.frac (2209901605253161893330526706605742632943089659911851663089779560353831689251287281259923939962272251085222954649) (687543260479744338110833652680847640654091230166674423287721123624717686898389092372110062017150688031796301091363473049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (687543260479744338110833652680847640654091230166674423287721123624717686898389092372110062017150688031796301091363473049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (687543260479744338110833652680847640654091230166674423287721123624717686898389092372110062017150688031796301091363473049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2209901605253161893330526706605742632943089659911851663089779560353831689251287281259923939962272251085222954649 : Int) * 687543260479744338110833652680847640654091230166674423287721123624717686898389092372110062017150688031796301091363473049 = (2209901605253161893330526706605742632943089659911851663089779560353831689251287281259923939962272251085222954649 : Int) * 687543260479744338110833652680847640654091230166674423287721123624717686898389092372110062017150688031796301091363473049 := rfl
  have hBridge19 : (q11EdgeS000G021082F02LogP4 * (q11EdgeS000G021082F02LogY ^ 2)) = q11EdgeS000G021082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082F02LogY ^ 2) 4 q11EdgeS000G021082F02LogP4 q11EdgeS000G021082F02LogP5 q11EdgeS000G021082F02LogP4_exact hBridge19
theorem q11EdgeS000G021082F02LogP6_exact : (q11EdgeS000G021082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G021082F02LogP6 := by
  have hBridge1 : q11EdgeS000G021082F02LogP6 = N3.frac (41043796423382923245592098256139337993078741176907100192692503960083982097173172812133514061262748418140350156975732529130886573327121) (637910917898622040122604927595560000432381117724317130751944891608588260621222267355185692249222143719447235604638731921039664180990366121722641) := rfl
  have hBridge2 : q11EdgeS000G021082F02LogP5 = N3.frac (2209901605253161893330526706605742632943089659911851663089779560353831689251287281259923939962272251085222954649) (687543260479744338110833652680847640654091230166674423287721123624717686898389092372110062017150688031796301091363473049) := rfl
  have hBridge3 : q11EdgeS000G021082F02LogY = N3.frac (-136281621973) (963230005803) := rfl
  have hInt4 : (963230005803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (963230005803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927812044079247413674809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136281621973 : Int) * (-136281621973 : Int) * (927812044079247413674809 : Int) = (18572680487591676412729 : Int) * 963230005803 * 963230005803 := rfl
  have hBridge8 : (q11EdgeS000G021082F02LogY * q11EdgeS000G021082F02LogY) = N3.frac (18572680487591676412729) (927812044079247413674809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082F02LogY ^ 2) = (q11EdgeS000G021082F02LogY * q11EdgeS000G021082F02LogY) := pow_two q11EdgeS000G021082F02LogY
  have hBridge10 : (q11EdgeS000G021082F02LogY ^ 2) = N3.frac (18572680487591676412729) (927812044079247413674809) := hBridge9.trans hBridge8
  have hInt11 : (687543260479744338110833652680847640654091230166674423287721123624717686898389092372110062017150688031796301091363473049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927812044079247413674809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (637910917898622040122604927595560000432381117724317130751944891608588260621222267355185692249222143719447235604638731921039664180990366121722641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2209901605253161893330526706605742632943089659911851663089779560353831689251287281259923939962272251085222954649 : Int) * (18572680487591676412729 : Int) * (637910917898622040122604927595560000432381117724317130751944891608588260621222267355185692249222143719447235604638731921039664180990366121722641 : Int) = (41043796423382923245592098256139337993078741176907100192692503960083982097173172812133514061262748418140350156975732529130886573327121 : Int) * 687543260479744338110833652680847640654091230166674423287721123624717686898389092372110062017150688031796301091363473049 * 927812044079247413674809 := rfl
  have hBridge15 : (q11EdgeS000G021082F02LogP5 * (q11EdgeS000G021082F02LogY ^ 2)) = N3.frac (41043796423382923245592098256139337993078741176907100192692503960083982097173172812133514061262748418140350156975732529130886573327121) (637910917898622040122604927595560000432381117724317130751944891608588260621222267355185692249222143719447235604638731921039664180990366121722641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (637910917898622040122604927595560000432381117724317130751944891608588260621222267355185692249222143719447235604638731921039664180990366121722641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (637910917898622040122604927595560000432381117724317130751944891608588260621222267355185692249222143719447235604638731921039664180990366121722641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41043796423382923245592098256139337993078741176907100192692503960083982097173172812133514061262748418140350156975732529130886573327121 : Int) * 637910917898622040122604927595560000432381117724317130751944891608588260621222267355185692249222143719447235604638731921039664180990366121722641 = (41043796423382923245592098256139337993078741176907100192692503960083982097173172812133514061262748418140350156975732529130886573327121 : Int) * 637910917898622040122604927595560000432381117724317130751944891608588260621222267355185692249222143719447235604638731921039664180990366121722641 := rfl
  have hBridge19 : (q11EdgeS000G021082F02LogP5 * (q11EdgeS000G021082F02LogY ^ 2)) = q11EdgeS000G021082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082F02LogY ^ 2) 5 q11EdgeS000G021082F02LogP5 q11EdgeS000G021082F02LogP6 q11EdgeS000G021082F02LogP5_exact hBridge19
def q11EdgeS000G021082F02LogPositive : QI := ⟨((437173629277 : Rat) / 137438953472), ((3497389034259 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G021082F02LogPositive_exact : logPos q11EdgeS000G021082F02LogArgument q11EdgeS000G021082F02LogK = q11EdgeS000G021082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G021082F02LogArgument q11EdgeS000G021082F02LogK q11EdgeS000G021082F02LogDown q11EdgeS000G021082F02LogUp q11EdgeS000G021082F02LogY q11EdgeS000G021082F02LogH0 q11EdgeS000G021082F02LogP6 q11EdgeS000G021082F02LogPositive
    q11EdgeS000G021082F02LogDown_exact q11EdgeS000G021082F02LogUp_exact q11EdgeS000G021082F02LogY_exact q11EdgeS000G021082F02LogH0_exact q11EdgeS000G021082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082F02LogDown = N3.frac (413474191915) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G021082F02LogUp = N3.frac (826948383831) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G021082F02LogY = N3.frac (-136281621973) (963230005803) := rfl
  have hBridge7 : q11EdgeS000G021082F02LogH0 = N3.frac (4230030715087655880249136086843458289431221790394132100137151674403466252376556046045276398484868025218843482547124583636) (4201653258487326510677316766382957803997224184351899253424962422151052531045711120051783712327031982416532951113887890855) := rfl
  have hBridge8 : q11EdgeS000G021082F02LogP6 = N3.frac (41043796423382923245592098256139337993078741176907100192692503960083982097173172812133514061262748418140350156975732529130886573327121) (637910917898622040122604927595560000432381117724317130751944891608588260621222267355185692249222143719447235604638731921039664180990366121722641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (413474191915 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 413474191914 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G021082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (963230005803 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 963230005802 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-136281621973 : Int) * 1 < (0 : Int) * 963230005803 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136281621972 rfl
  have hBridge16 : q11EdgeS000G021082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G021082F02LogY) = N3.frac (136281621973) (963230005803) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-136281621973) (963230005803))
  have hInt18 : (963230005803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4201653258487326510677316766382957803997224184351899253424962422151052531045711120051783712327031982416532951113887890855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4047158492554941373881667570343525640864550387689171859670597921513615265221718159825741254885267899056843628464570948422153080631565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-136281621973 : Int) * (4230030715087655880249136086843458289431221790394132100137151674403466252376556046045276398484868025218843482547124583636 : Int) * (4047158492554941373881667570343525640864550387689171859670597921513615265221718159825741254885267899056843628464570948422153080631565 : Int) = (-576475446847754786230823321247032681428258989222013353548315885944017168087244823914789939780613694173669458084742055665216373833828 : Int) * 963230005803 * 4201653258487326510677316766382957803997224184351899253424962422151052531045711120051783712327031982416532951113887890855 := rfl
  have hBridge22 : (q11EdgeS000G021082F02LogY * q11EdgeS000G021082F02LogH0) = N3.frac (-576475446847754786230823321247032681428258989222013353548315885944017168087244823914789939780613694173669458084742055665216373833828) (4047158492554941373881667570343525640864550387689171859670597921513615265221718159825741254885267899056843628464570948422153080631565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4047158492554941373881667570343525640864550387689171859670597921513615265221718159825741254885267899056843628464570948422153080631565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4047158492554941373881667570343525640864550387689171859670597921513615265221718159825741254885267899056843628464570948422153080631565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-576475446847754786230823321247032681428258989222013353548315885944017168087244823914789939780613694173669458084742055665216373833828 : Int) * (4047158492554941373881667570343525640864550387689171859670597921513615265221718159825741254885267899056843628464570948422153080631565 : Int) = (-1152950893695509572461646642494065362856517978444026707096631771888034336174489647829579879561227388347338916169484111330432747667656 : Int) * 1 * 4047158492554941373881667570343525640864550387689171859670597921513615265221718159825741254885267899056843628464570948422153080631565 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G021082F02LogY * q11EdgeS000G021082F02LogH0)) = N3.frac (-1152950893695509572461646642494065362856517978444026707096631771888034336174489647829579879561227388347338916169484111330432747667656) (4047158492554941373881667570343525640864550387689171859670597921513615265221718159825741254885267899056843628464570948422153080631565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (963230005803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (637910917898622040122604927595560000432381117724317130751944891608588260621222267355185692249222143719447235604638731921039664180990366121722641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (614454937149286764273000443239347654053517146534701616008408187697676676282817600969488331807360817617119260755408473962021597066848521601713994094786485723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (136281621973 : Int) * (41043796423382923245592098256139337993078741176907100192692503960083982097173172812133514061262748418140350156975732529130886573327121 : Int) * (614454937149286764273000443239347654053517146534701616008408187697676676282817600969488331807360817617119260755408473962021597066848521601713994094786485723 : Int) = (5593515148508241003579456573099053786787233495493962545800155281718970729499454089100180910901089842948006935750817989469774694224508048990429733 : Int) * 963230005803 * 637910917898622040122604927595560000432381117724317130751944891608588260621222267355185692249222143719447235604638731921039664180990366121722641 := rfl
  have hBridge32 : ((-q11EdgeS000G021082F02LogY) * q11EdgeS000G021082F02LogP6) = N3.frac (5593515148508241003579456573099053786787233495493962545800155281718970729499454089100180910901089842948006935750817989469774694224508048990429733) (614454937149286764273000443239347654053517146534701616008408187697676676282817600969488331807360817617119260755408473962021597066848521601713994094786485723) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (963230005803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (963230005803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (927812044079247413674809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-136281621973 : Int) * (-136281621973 : Int) * (927812044079247413674809 : Int) = (18572680487591676412729 : Int) * 963230005803 * 963230005803 := rfl
  have hBridge37 : (q11EdgeS000G021082F02LogY * q11EdgeS000G021082F02LogY) = N3.frac (18572680487591676412729) (927812044079247413674809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G021082F02LogY ^ 2) = (q11EdgeS000G021082F02LogY * q11EdgeS000G021082F02LogY) := pow_two q11EdgeS000G021082F02LogY
  have hBridge39 : (q11EdgeS000G021082F02LogY ^ 2) = N3.frac (18572680487591676412729) (927812044079247413674809) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (927812044079247413674809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (927812044079247413674809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 927812044079247413674809 - (18572680487591676412729 : Int) * 1) * (927812044079247413674809 : Int) = (909239363591655737262080 : Int) * 1 * 927812044079247413674809 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G021082F02LogY ^ 2)) = N3.frac (909239363591655737262080) (927812044079247413674809) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (614454937149286764273000443239347654053517146534701616008408187697676676282817600969488331807360817617119260755408473962021597066848521601713994094786485723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (927812044079247413674809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (602154951075035947475933630452601654824585528392597230254484822150968891261671420865360950201053277547697088906815660196454113242305830627839219167144181760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (909239363591655737262080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (5593515148508241003579456573099053786787233495493962545800155281718970729499454089100180910901089842948006935750817989469774694224508048990429733 : Int) * 927812044079247413674809 * (602154951075035947475933630452601654824585528392597230254484822150968891261671420865360950201053277547697088906815660196454113242305830627839219167144181760 : Int) = (5593515148508241003579456573099053786787233495493962545800155281718970729499454089100180910901089842948006935750817989469774694224508048990429733 : Int) * 614454937149286764273000443239347654053517146534701616008408187697676676282817600969488331807360817617119260755408473962021597066848521601713994094786485723 * (909239363591655737262080 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G021082F02LogY) * q11EdgeS000G021082F02LogP6) / ((1 : Rat) - (q11EdgeS000G021082F02LogY ^ 2))) = N3.frac (5593515148508241003579456573099053786787233495493962545800155281718970729499454089100180910901089842948006935750817989469774694224508048990429733) (602154951075035947475933630452601654824585528392597230254484822150968891261671420865360950201053277547697088906815660196454113242305830627839219167144181760) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (602154951075035947475933630452601654824585528392597230254484822150968891261671420865360950201053277547697088906815660196454113242305830627839219167144181760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (301077475537517973737966815226300827412292764196298615127242411075484445630835710432680475100526638773848544453407830098227056621152915313919609583572090880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (5593515148508241003579456573099053786787233495493962545800155281718970729499454089100180910901089842948006935750817989469774694224508048990429733 : Int) * (301077475537517973737966815226300827412292764196298615127242411075484445630835710432680475100526638773848544453407830098227056621152915313919609583572090880 : Int) = (5593515148508241003579456573099053786787233495493962545800155281718970729499454089100180910901089842948006935750817989469774694224508048990429733 : Int) * 1 * 602154951075035947475933630452601654824585528392597230254484822150968891261671420865360950201053277547697088906815660196454113242305830627839219167144181760 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G021082F02LogY) * q11EdgeS000G021082F02LogP6) / ((1 : Rat) - (q11EdgeS000G021082F02LogY ^ 2)))) = N3.frac (5593515148508241003579456573099053786787233495493962545800155281718970729499454089100180910901089842948006935750817989469774694224508048990429733) (301077475537517973737966815226300827412292764196298615127242411075484445630835710432680475100526638773848544453407830098227056621152915313919609583572090880) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS000G021082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G021082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G021082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G021082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((826948383831 : Int) * 549755813888 - (413474191915 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G021082F02LogUp - q11EdgeS000G021082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (826948383830 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (413474191915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (826948383830 : Int) = (1 : Int) * 1099511627776 * (413474191915 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G021082F02LogUp - q11EdgeS000G021082F02LogDown) / q11EdgeS000G021082F02LogDown) = N3.frac (1) (826948383830) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (4047158492554941373881667570343525640864550387689171859670597921513615265221718159825741254885267899056843628464570948422153080631565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (301077475537517973737966815226300827412292764196298615127242411075484445630835710432680475100526638773848544453407830098227056621152915313919609583572090880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (662370446182539542223526993497861820307044081231856953279933304366065780387838562951897045221158605302466797797497226216099524566536413690623141083858599936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1152950893695509572461646642494065362856517978444026707096631771888034336174489647829579879561227388347338916169484111330432747667656 : Int) * 301077475537517973737966815226300827412292764196298615127242411075484445630835710432680475100526638773848544453407830098227056621152915313919609583572090880 - (5593515148508241003579456573099053786787233495493962545800155281718970729499454089100180910901089842948006935750817989469774694224508048990429733 : Int) * 4047158492554941373881667570343525640864550387689171859670597921513615265221718159825741254885267899056843628464570948422153080631565) * (662370446182539542223526993497861820307044081231856953279933304366065780387838562951897045221158605302466797797497226216099524566536413690623141083858599936 : Int) = (-188695500642810186445845851718218021890389306653601176682629600866426355815742380425444981562812818388380442197709567902257901248260988287646891832996976619 : Int) * 4047158492554941373881667570343525640864550387689171859670597921513615265221718159825741254885267899056843628464570948422153080631565 * 301077475537517973737966815226300827412292764196298615127242411075484445630835710432680475100526638773848544453407830098227056621152915313919609583572090880 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G021082F02LogY * q11EdgeS000G021082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G021082F02LogY) * q11EdgeS000G021082F02LogP6) / ((1 : Rat) - (q11EdgeS000G021082F02LogY ^ 2))))) = N3.frac (-188695500642810186445845851718218021890389306653601176682629600866426355815742380425444981562812818388380442197709567902257901248260988287646891832996976619) (662370446182539542223526993497861820307044081231856953279933304366065780387838562951897045221158605302466797797497226216099524566536413690623141083858599936) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G021082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (662370446182539542223526993497861820307044081231856953279933304366065780387838562951897045221158605302466797797497226216099524566536413690623141083858599936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (63168568247083620283463191365991766005234153865037627532952623783690050162109237952413277170291767626043967990636561032876923042920724267065347774873600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-188695500642810186445845851718218021890389306653601176682629600866426355815742380425444981562812818388380442197709567902257901248260988287646891832996976619 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 662370446182539542223526993497861820307044081231856953279933304366065780387838562951897045221158605302466797797497226216099524566536413690623141083858599936) * (63168568247083620283463191365991766005234153865037627532952623783690050162109237952413277170291767626043967990636561032876923042920724267065347774873600000000000000000000 : Int) = (200930169643925779379805538790925984834970694451604361535493004111266174000530753400094390215282737633682020158169483087133710024240652203424105303961194222606768114776581 : Int) * 662370446182539542223526993497861820307044081231856953279933304366065780387838562951897045221158605302466797797497226216099524566536413690623141083858599936 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G021082F02LogY * q11EdgeS000G021082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G021082F02LogY) * q11EdgeS000G021082F02LogP6) / ((1 : Rat) - (q11EdgeS000G021082F02LogY ^ 2))))) + ((q11EdgeS000G021082F02LogK : Rat) * L2.lo)) = N3.frac (200930169643925779379805538790925984834970694451604361535493004111266174000530753400094390215282737633682020158169483087133710024240652203424105303961194222606768114776581) (63168568247083620283463191365991766005234153865037627532952623783690050162109237952413277170291767626043967990636561032876923042920724267065347774873600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (4047158492554941373881667570343525640864550387689171859670597921513615265221718159825741254885267899056843628464570948422153080631565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (301077475537517973737966815226300827412292764196298615127242411075484445630835710432680475100526638773848544453407830098227056621152915313919609583572090880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (3311852230912697711117634967489309101535220406159284766399666521830328901939192814759485226105793026512333988987486131080497622832682068453115705419292999680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1152950893695509572461646642494065362856517978444026707096631771888034336174489647829579879561227388347338916169484111330432747667656 : Int) * 301077475537517973737966815226300827412292764196298615127242411075484445630835710432680475100526638773848544453407830098227056621152915313919609583572090880 + (5593515148508241003579456573099053786787233495493962545800155281718970729499454089100180910901089842948006935750817989469774694224508048990429733 : Int) * 4047158492554941373881667570343525640864550387689171859670597921513615265221718159825741254885267899056843628464570948422153080631565) * (3311852230912697711117634967489309101535220406159284766399666521830328901939192814759485226105793026512333988987486131080497622832682068453115705419292999680 : Int) = (-943477503090993598962047956512342064843767349958686746512280828324528362880894546078236917853860111902078234443691686924771510472969898165295282087195428969 : Int) * 4047158492554941373881667570343525640864550387689171859670597921513615265221718159825741254885267899056843628464570948422153080631565 * 301077475537517973737966815226300827412292764196298615127242411075484445630835710432680475100526638773848544453407830098227056621152915313919609583572090880 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G021082F02LogY * q11EdgeS000G021082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G021082F02LogY) * q11EdgeS000G021082F02LogP6) / ((1 : Rat) - (q11EdgeS000G021082F02LogY ^ 2))))) = N3.frac (-943477503090993598962047956512342064843767349958686746512280828324528362880894546078236917853860111902078234443691686924771510472969898165295282087195428969) (3311852230912697711117634967489309101535220406159284766399666521830328901939192814759485226105793026512333988987486131080497622832682068453115705419292999680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3311852230912697711117634967489309101535220406159284766399666521830328901939192814759485226105793026512333988987486131080497622832682068453115705419292999680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (826948383830 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (3311852230912697711117634967489309101535220406159284766399666521830328901939192814759485226105793026512333988987486131080497622832682068453115705419292999680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-943477503090993598962047956512342064843767349958686746512280828324528362880894546078236917853860111902078234443691686924771510472969898165295282087195428969 : Int) * 826948383830 + (1 : Int) * 3311852230912697711117634967489309101535220406159284766399666521830328901939192814759485226105793026512333988987486131080497622832682068453115705419292999680) * (3311852230912697711117634967489309101535220406159284766399666521830328901939192814759485226105793026512333988987486131080497622832682068453115705419292999680 : Int) = (-943477503086988690922233065141944070934081001183885948669648584424228113929828972409227437887948361815980006405859240110994313359029324660041803577046714473 : Int) * 3311852230912697711117634967489309101535220406159284766399666521830328901939192814759485226105793026512333988987486131080497622832682068453115705419292999680 * 826948383830 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G021082F02LogY * q11EdgeS000G021082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G021082F02LogY) * q11EdgeS000G021082F02LogP6) / ((1 : Rat) - (q11EdgeS000G021082F02LogY ^ 2))))) + ((q11EdgeS000G021082F02LogUp - q11EdgeS000G021082F02LogDown) / q11EdgeS000G021082F02LogDown)) = N3.frac (-943477503086988690922233065141944070934081001183885948669648584424228113929828972409227437887948361815980006405859240110994313359029324660041803577046714473) (3311852230912697711117634967489309101535220406159284766399666521830328901939192814759485226105793026512333988987486131080497622832682068453115705419292999680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G021082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3311852230912697711117634967489309101535220406159284766399666521830328901939192814759485226105793026512333988987486131080497622832682068453115705419292999680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (63168568247083620283463191365991766005234153865037627532952623783690050162109237952413277170291767626043967990636561032876923042920724267065347774873600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-943477503086988690922233065141944070934081001183885948669648584424228113929828972409227437887948361815980006405859240110994313359029324660041803577046714473 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 3311852230912697711117634967489309101535220406159284766399666521830328901939192814759485226105793026512333988987486131080497622832682068453115705419292999680) * (63168568247083620283463191365991766005234153865037627532952623783690050162109237952413277170291767626043967990636561032876923042920724267065347774873600000000000000000000 : Int) = (200930169646349299302511293158825107589515023273197960478272078244923631142042313121605260470482393055887365897786212146979765299723078797845399396179623386811662724744699 : Int) * 3311852230912697711117634967489309101535220406159284766399666521830328901939192814759485226105793026512333988987486131080497622832682068453115705419292999680 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G021082F02LogY * q11EdgeS000G021082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G021082F02LogY) * q11EdgeS000G021082F02LogP6) / ((1 : Rat) - (q11EdgeS000G021082F02LogY ^ 2))))) + ((q11EdgeS000G021082F02LogUp - q11EdgeS000G021082F02LogDown) / q11EdgeS000G021082F02LogDown)) + ((q11EdgeS000G021082F02LogK : Rat) * L2.hi)) = N3.frac (200930169646349299302511293158825107589515023273197960478272078244923631142042313121605260470482393055887365897786212146979765299723078797845399396179623386811662724744699) (63168568247083620283463191365991766005234153865037627532952623783690050162109237952413277170291767626043967990636561032876923042920724267065347774873600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (63168568247083620283463191365991766005234153865037627532952623783690050162109237952413277170291767626043967990636561032876923042920724267065347774873600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3497389034216 : Int) * 63168568247083620283463191365991766005234153865037627532952623783690050162109237952413277170291767626043967990636561032876923042920724267065347774873600000000000000000000 ≤ (200930169643925779379805538790925984834970694451604361535493004111266174000530753400094390215282737633682020158169483087133710024240652203424105303961194222606768114776581 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25389195045244691060608228180381198758751440658008139315594966583396599003024768549403383097844128968153011789925845840540162295807992709463424960156907832573373873913856 rfl
  have hInt115 : (200930169643925779379805538790925984834970694451604361535493004111266174000530753400094390215282737633682020158169483087133710024240652203424105303961194222606768114776581 : Int) * 1099511627776 < ((3497389034216 : Int)+1) * 63168568247083620283463191365991766005234153865037627532952623783690050162109237952413277170291767626043967990636561032876923042920724267065347774873600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37779373201838929222854963185610567246482713207029488217357657200293451159084469403009894072447638657890956200710715192336760747112731557601922814716692167426626126086143 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G021082F02LogY * q11EdgeS000G021082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G021082F02LogY) * q11EdgeS000G021082F02LogP6) / ((1 : Rat) - (q11EdgeS000G021082F02LogY ^ 2))))) + ((q11EdgeS000G021082F02LogK : Rat) * L2.lo))) = N3.frac (3497389034216) 1099511627776 := root129_rdn_cert (3497389034216 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (63168568247083620283463191365991766005234153865037627532952623783690050162109237952413277170291767626043967990636561032876923042920724267065347774873600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3497389034259 : Int)-1) * 63168568247083620283463191365991766005234153865037627532952623783690050162109237952413277170291767626043967990636561032876923042920724267065347774873600000000000000000000 < (200930169646349299302511293158825107589515023273197960478272078244923631142042313121605260470482393055887365897786212146979765299723078797845399396179623386811662724744699 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36997663829502326485940612020202910318686850243560264779472457732745502713490970920959403088894118569162775135288638377864363007726801544216123696140573225147431517159423 rfl
  have hInt119 : (200930169646349299302511293158825107589515023273197960478272078244923631142042313121605260470482393055887365897786212146979765299723078797845399396179623386811662724744699 : Int) * 1099511627776 ≤ (3497389034259 : Int) * 63168568247083620283463191365991766005234153865037627532952623783690050162109237952413277170291767626043967990636561032876923042920724267065347774873600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26170904417581293797522579345788855686547303621477362753480166050944547448618267031453874081397649056881192855347922655012560035193922722849224078733026774852568482840576 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G021082F02LogY * q11EdgeS000G021082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G021082F02LogY) * q11EdgeS000G021082F02LogP6) / ((1 : Rat) - (q11EdgeS000G021082F02LogY ^ 2))))) + ((q11EdgeS000G021082F02LogUp - q11EdgeS000G021082F02LogDown) / q11EdgeS000G021082F02LogDown)) + ((q11EdgeS000G021082F02LogK : Rat) * L2.hi))) = N3.frac (3497389034259) 1099511627776 := root129_rup_cert (3497389034259 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G021082F02LogPositive.lo = N3.frac (437173629277) (137438953472) := rfl
  have hBridge122 : q11EdgeS000G021082F02LogPositive.hi = N3.frac (3497389034259) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3497389034216 : Int) * 137438953472 = (437173629277 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G021082F02LogY * q11EdgeS000G021082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G021082F02LogY) * q11EdgeS000G021082F02LogP6) / ((1 : Rat) - (q11EdgeS000G021082F02LogY ^ 2))))) + ((q11EdgeS000G021082F02LogK : Rat) * L2.lo))) = q11EdgeS000G021082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3497389034259 : Int) * 1099511627776 = (3497389034259 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G021082F02LogY * q11EdgeS000G021082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G021082F02LogY) * q11EdgeS000G021082F02LogP6) / ((1 : Rat) - (q11EdgeS000G021082F02LogY ^ 2))))) + ((q11EdgeS000G021082F02LogUp - q11EdgeS000G021082F02LogDown) / q11EdgeS000G021082F02LogDown)) + ((q11EdgeS000G021082F02LogK : Rat) * L2.hi))) = q11EdgeS000G021082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G021082F02LogValue : QI := ⟨((437173629277 : Rat) / 137438953472), ((3497389034259 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G021082F02LogValue_exact : logI q11EdgeS000G021082F02LogArgument = q11EdgeS000G021082F02LogValue := by
  refine q11LogI082_exact q11EdgeS000G021082F02LogArgument q11EdgeS000G021082F02LogK q11EdgeS000G021082F02LogPositive q11EdgeS000G021082F02LogValue q11EdgeS000G021082F02LogK_exact q11EdgeS000G021082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082F02LogArgument = N3.frac (2351607322193669372604089688265037125165481) (97709378136278240986551522360162025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97709378136278240986551522360162025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97709378136278240986551522360162024999999 rfl
  have hInt7 : (0 : Int) * 97709378136278240986551522360162025000000 < (2351607322193669372604089688265037125165481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2351607322193669372604089688265037125165480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G021082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G021082F02LogPositive.lo = N3.frac (437173629277) (137438953472) := rfl
  have hBridge10 : q11EdgeS000G021082F02LogPositive.hi = N3.frac (3497389034259) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G021082F02LogValue.lo = N3.frac (437173629277) (137438953472) := rfl
  have hBridge12 : q11EdgeS000G021082F02LogValue.hi = N3.frac (3497389034259) (1099511627776) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (437173629277 : Int) * 137438953472 = (437173629277 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS000G021082F02LogPositive.lo = q11EdgeS000G021082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3497389034259 : Int) * 1099511627776 = (3497389034259 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G021082F02LogPositive.hi = q11EdgeS000G021082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G021082F02AtanMagnitude : Rat := ((1533449717631894540941 : Rat) / 11801935787500000000)
def q11EdgeS000G021082F02AtanReduced : Rat := ((11801935787500000000 : Rat) / 1533449717631894540941)
def q11EdgeS000G021082F02AtanRatio : Rat := ((11801935787500000000 : Rat) / 1533449717631894540941)
def q11EdgeS000G021082F02AtanDown : Rat := ((2115551211 : Rat) / 274877906944)
def q11EdgeS000G021082F02AtanUp : Rat := ((8462204845 : Rat) / 1099511627776)
def q11EdgeS000G021082F02AtanIndex : Nat := 0
theorem q11EdgeS000G021082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G021082F02AtanArgument = q11EdgeS000G021082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G021082F02AtanArgument = N3.frac (1533449717631894540941) (11801935787500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11801935787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11801935787499999999 rfl
  have hInt5 : (0 : Int) * 11801935787500000000 ≤ (1533449717631894540941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1533449717631894540941 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G021082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G021082F02AtanMagnitude = N3.frac (1533449717631894540941) (11801935787500000000) := rfl
  have hInt8 : (11801935787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11801935787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1533449717631894540941 : Int) * 11801935787500000000 = (1533449717631894540941 : Int) * 11801935787500000000 := rfl
  have hBridge11 : q11EdgeS000G021082F02AtanArgument = q11EdgeS000G021082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G021082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G021082F02AtanMagnitude = q11EdgeS000G021082F02AtanReduced := by
  have hBridge1 : q11EdgeS000G021082F02AtanMagnitude = N3.frac (1533449717631894540941) (11801935787500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11801935787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11801935787499999999 rfl
  have hInt5 : (1 : Int) * 11801935787500000000 < (1533449717631894540941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1521647781844394540940 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G021082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (11801935787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1533449717631894540941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1533449717631894540941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 11801935787500000000 * (1533449717631894540941 : Int) = (11801935787500000000 : Int) * 1 * (1533449717631894540941 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G021082F02AtanMagnitude) = N3.frac (11801935787500000000) (1533449717631894540941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G021082F02AtanReduced = N3.frac (11801935787500000000) (1533449717631894540941) := rfl
  have hInt14 : (1533449717631894540941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1533449717631894540941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11801935787500000000 : Int) * 1533449717631894540941 = (11801935787500000000 : Int) * 1533449717631894540941 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G021082F02AtanMagnitude) = q11EdgeS000G021082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G021082F02AtanIndex_exact : atIdx q11EdgeS000G021082F02AtanReduced = q11EdgeS000G021082F02AtanIndex := by
  have hBridge1 : q11EdgeS000G021082F02AtanReduced = N3.frac (11801935787500000000) (1533449717631894540941) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1533449717631894540941 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1533449717631894540940 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (11801935787500000000 : Int) * 8 < (1 : Int) * 1533449717631894540941 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1439034231331894540940 rfl
  have hBridge13 : q11EdgeS000G021082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G021082F02AtanIndex]
theorem q11EdgeS000G021082F02AtanRatio_exact : (q11EdgeS000G021082F02AtanReduced - (q11EdgeS000G021082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G021082F02AtanReduced * ((q11EdgeS000G021082F02AtanIndex : Rat) / 4)) = q11EdgeS000G021082F02AtanRatio := by
  have hBridge1 : q11EdgeS000G021082F02AtanReduced = N3.frac (11801935787500000000) (1533449717631894540941) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G021082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G021082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G021082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G021082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1533449717631894540941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1533449717631894540941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((11801935787500000000 : Int) * 1 - (0 : Int) * 1533449717631894540941) * (1533449717631894540941 : Int) = (11801935787500000000 : Int) * 1533449717631894540941 * 1 := rfl
  have hBridge16 : (q11EdgeS000G021082F02AtanReduced - ((q11EdgeS000G021082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (11801935787500000000) (1533449717631894540941) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1533449717631894540941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11801935787500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1533449717631894540941 * 1 := rfl
  have hBridge22 : (q11EdgeS000G021082F02AtanReduced * ((q11EdgeS000G021082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G021082F02AtanReduced * ((q11EdgeS000G021082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1533449717631894540941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1533449717631894540941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (11801935787500000000 : Int) * 1 * (1533449717631894540941 : Int) = (11801935787500000000 : Int) * 1533449717631894540941 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G021082F02AtanReduced - ((q11EdgeS000G021082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G021082F02AtanReduced * ((q11EdgeS000G021082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (11801935787500000000) (1533449717631894540941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G021082F02AtanRatio = N3.frac (11801935787500000000) (1533449717631894540941) := rfl
  have hInt35 : (1533449717631894540941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1533449717631894540941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (11801935787500000000 : Int) * 1533449717631894540941 = (11801935787500000000 : Int) * 1533449717631894540941 := rfl
  have hBridge38 : ((q11EdgeS000G021082F02AtanReduced - ((q11EdgeS000G021082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G021082F02AtanReduced * ((q11EdgeS000G021082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G021082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G021082F02AtanDown_exact : rdn q11EdgeS000G021082F02AtanRatio = q11EdgeS000G021082F02AtanDown := by
  have hBridge1 : q11EdgeS000G021082F02AtanRatio = N3.frac (11801935787500000000) (1533449717631894540941) := rfl
  have hInt2 : 0 < (1533449717631894540941 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (8462204844 : Int) * 1533449717631894540941 ≤ (11801935787500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46903240351913481796 rfl
  have hInt4 : (11801935787500000000 : Int) * 1099511627776 < ((8462204844 : Int)+1) * 1533449717631894540941 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1486546477279981059144 rfl
  have hBridge5 : (rdn q11EdgeS000G021082F02AtanRatio) = N3.frac (8462204844) 1099511627776 := root129_rdn_cert (8462204844 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G021082F02AtanDown = N3.frac (2115551211) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8462204844 : Int) * 274877906944 = (2115551211 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G021082F02AtanRatio) = q11EdgeS000G021082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G021082F02AtanUp_exact : rup q11EdgeS000G021082F02AtanRatio = q11EdgeS000G021082F02AtanUp := by
  have hBridge1 : q11EdgeS000G021082F02AtanRatio = N3.frac (11801935787500000000) (1533449717631894540941) := rfl
  have hInt2 : 0 < (1533449717631894540941 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((8462204845 : Int)-1) * 1533449717631894540941 < (11801935787500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46903240351913481795 rfl
  have hInt4 : (11801935787500000000 : Int) * 1099511627776 ≤ (8462204845 : Int) * 1533449717631894540941 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1486546477279981059145 rfl
  have hBridge5 : (rup q11EdgeS000G021082F02AtanRatio) = N3.frac (8462204845) 1099511627776 := root129_rup_cert (8462204845 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G021082F02AtanUp = N3.frac (8462204845) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8462204845 : Int) * 1099511627776 = (8462204845 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G021082F02AtanRatio) = q11EdgeS000G021082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G021082F02AtanH0 : Rat := ((948092054791985616439611488124960966823964531808723154254182635903999268329981598469169022155835325758291438829195157 : Rat) / (385 * 2 ^ 380))
def q11EdgeS000G021082F02AtanH1 : Rat := ((12547695670859822618893796066977510274556758963500272166156567182993912149844418481156023414729 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS000G021082F02AtanH2 : Rat := ((33213249058444057694576662917248447824606390649851329148988604057875237 : Rat) / (385 * 2 ^ 228))
def q11EdgeS000G021082F02AtanH3 : Rat := ((62796005442491374399403703927892658828104418775 : Rat) / (77 * 2 ^ 152))
def q11EdgeS000G021082F02AtanH4 : Rat := ((831096220972720285511807 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G021082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G021082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G021082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G021082F02AtanP1 : Rat := ((4475556926363566521 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G021082F02AtanP2 : Rat := ((20030609801120894798378729507192043441 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G021082F02AtanP3 : Rat := ((89648134434692562397103322039247467961790278078725238761 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G021082F02AtanP4 : Rat := ((401225329004760452667604411905652724335705409799631767920501907857231120481 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G021082F02AtanP5 : Rat := ((1795706800259756427910733251747247014392224237145314683087958360050580843664996084572209016601 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G021082F02AtanP6 : Rat := ((8036788007620710354115383455398785563592704633450997493694608136304485363144251511430559327314794333976456815121 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G021082F02AtanH6_exact : hsum (-q11EdgeS000G021082F02AtanDown ^ 2) 6 0 = q11EdgeS000G021082F02AtanH6 := by
  have hBridge1 : q11EdgeS000G021082F02AtanDown = N3.frac (2115551211) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2115551211 : Int) * (2115551211 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (4475556926363566521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G021082F02AtanDown * q11EdgeS000G021082F02AtanDown) = N3.frac (4475556926363566521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F02AtanDown ^ 2) = (q11EdgeS000G021082F02AtanDown * q11EdgeS000G021082F02AtanDown) := pow_two q11EdgeS000G021082F02AtanDown
  have hBridge8 : (q11EdgeS000G021082F02AtanDown ^ 2) = N3.frac (4475556926363566521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082F02AtanDown ^ 2)) = N3.frac (-4475556926363566521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4475556926363566521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G021082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G021082F02AtanH5_exact : hsum (-q11EdgeS000G021082F02AtanDown ^ 2) 5 1 = q11EdgeS000G021082F02AtanH5 := by
  have hBridge1 : q11EdgeS000G021082F02AtanDown = N3.frac (2115551211) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2115551211 : Int) * (2115551211 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (4475556926363566521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G021082F02AtanDown * q11EdgeS000G021082F02AtanDown) = N3.frac (4475556926363566521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F02AtanDown ^ 2) = (q11EdgeS000G021082F02AtanDown * q11EdgeS000G021082F02AtanDown) := pow_two q11EdgeS000G021082F02AtanDown
  have hBridge8 : (q11EdgeS000G021082F02AtanDown ^ 2) = N3.frac (4475556926363566521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082F02AtanDown ^ 2)) = N3.frac (-4475556926363566521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4475556926363566521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4475556926363566521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G021082F02AtanDown ^ 2)) * q11EdgeS000G021082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G021082F02AtanDown ^ 2)) * q11EdgeS000G021082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G021082F02AtanDown ^ 2)) * q11EdgeS000G021082F02AtanH6)) = q11EdgeS000G021082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082F02AtanDown ^ 2) 5 0 q11EdgeS000G021082F02AtanH6 q11EdgeS000G021082F02AtanH5 q11EdgeS000G021082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0dff51781c726e0e : q11EdgeS000G021082F02AtanH4 = N3.frac (831096220972720285511807) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G021082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082F02AtanH4_exact : hsum (-q11EdgeS000G021082F02AtanDown ^ 2) 4 2 = q11EdgeS000G021082F02AtanH4 := by
  have hBridge1 : q11EdgeS000G021082F02AtanDown = N3.frac (2115551211) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2115551211 : Int) * (2115551211 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (4475556926363566521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G021082F02AtanDown * q11EdgeS000G021082F02AtanDown) = N3.frac (4475556926363566521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F02AtanDown ^ 2) = (q11EdgeS000G021082F02AtanDown * q11EdgeS000G021082F02AtanDown) := pow_two q11EdgeS000G021082F02AtanDown
  have hBridge8 : (q11EdgeS000G021082F02AtanDown ^ 2) = N3.frac (4475556926363566521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082F02AtanDown ^ 2)) = N3.frac (-4475556926363566521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4475556926363566521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082F02AtanH4 = N3.frac (831096220972720285511807) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_0dff51781c726e0e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4475556926363566521 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-4475556926363566521 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G021082F02AtanDown ^ 2)) * q11EdgeS000G021082F02AtanH5) = N3.frac (-4475556926363566521) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-4475556926363566521 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (831096220972720285511807 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G021082F02AtanDown ^ 2)) * q11EdgeS000G021082F02AtanH5)) = N3.frac (831096220972720285511807) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (831096220972720285511807 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (831096220972720285511807 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G021082F02AtanDown ^ 2)) * q11EdgeS000G021082F02AtanH5)) = q11EdgeS000G021082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082F02AtanDown ^ 2) 4 1 q11EdgeS000G021082F02AtanH5 q11EdgeS000G021082F02AtanH4 q11EdgeS000G021082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c22373112f1749d3 : q11EdgeS000G021082F02AtanH3 = N3.frac (62796005442491374399403703927892658828104418775) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G021082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082F02AtanH3_exact : hsum (-q11EdgeS000G021082F02AtanDown ^ 2) 3 3 = q11EdgeS000G021082F02AtanH3 := by
  have hBridge1 : q11EdgeS000G021082F02AtanDown = N3.frac (2115551211) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2115551211 : Int) * (2115551211 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (4475556926363566521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G021082F02AtanDown * q11EdgeS000G021082F02AtanDown) = N3.frac (4475556926363566521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F02AtanDown ^ 2) = (q11EdgeS000G021082F02AtanDown * q11EdgeS000G021082F02AtanDown) := pow_two q11EdgeS000G021082F02AtanDown
  have hBridge8 : (q11EdgeS000G021082F02AtanDown ^ 2) = N3.frac (4475556926363566521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082F02AtanDown ^ 2)) = N3.frac (-4475556926363566521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4475556926363566521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082F02AtanH3 = N3.frac (62796005442491374399403703927892658828104418775) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_c22373112f1749d3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082F02AtanH4 = N3.frac (831096220972720285511807) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_0dff51781c726e0e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4475556926363566521 : Int) * (831096220972720285511807 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-413290938694338165839818269303881819490383 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G021082F02AtanDown ^ 2)) * q11EdgeS000G021082F02AtanH4) = N3.frac (-413290938694338165839818269303881819490383) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-413290938694338165839818269303881819490383 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62796005442491374399403703927892658828104418775 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G021082F02AtanDown ^ 2)) * q11EdgeS000G021082F02AtanH4)) = N3.frac (62796005442491374399403703927892658828104418775) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62796005442491374399403703927892658828104418775 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62796005442491374399403703927892658828104418775 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G021082F02AtanDown ^ 2)) * q11EdgeS000G021082F02AtanH4)) = q11EdgeS000G021082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082F02AtanDown ^ 2) 3 2 q11EdgeS000G021082F02AtanH4 q11EdgeS000G021082F02AtanH3 q11EdgeS000G021082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c7088bf1b1556b63 : q11EdgeS000G021082F02AtanH2 = N3.frac (33213249058444057694576662917248447824606390649851329148988604057875237) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G021082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082F02AtanH2_exact : hsum (-q11EdgeS000G021082F02AtanDown ^ 2) 2 4 = q11EdgeS000G021082F02AtanH2 := by
  have hBridge1 : q11EdgeS000G021082F02AtanDown = N3.frac (2115551211) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2115551211 : Int) * (2115551211 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (4475556926363566521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G021082F02AtanDown * q11EdgeS000G021082F02AtanDown) = N3.frac (4475556926363566521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F02AtanDown ^ 2) = (q11EdgeS000G021082F02AtanDown * q11EdgeS000G021082F02AtanDown) := pow_two q11EdgeS000G021082F02AtanDown
  have hBridge8 : (q11EdgeS000G021082F02AtanDown ^ 2) = N3.frac (4475556926363566521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082F02AtanDown ^ 2)) = N3.frac (-4475556926363566521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4475556926363566521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082F02AtanH2 = N3.frac (33213249058444057694576662917248447824606390649851329148988604057875237) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c7088bf1b1556b63
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082F02AtanH3 = N3.frac (62796005442491374399403703927892658828104418775) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_c22373112f1749d3
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-4475556926363566521 : Int) * (62796005442491374399403703927892658828104418775 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-281047097106106490619933991947433062914255743731229546208753831775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G021082F02AtanDown ^ 2)) * q11EdgeS000G021082F02AtanH3) = N3.frac (-281047097106106490619933991947433062914255743731229546208753831775) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-281047097106106490619933991947433062914255743731229546208753831775 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33213249058444057694576662917248447824606390649851329148988604057875237 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G021082F02AtanDown ^ 2)) * q11EdgeS000G021082F02AtanH3)) = N3.frac (33213249058444057694576662917248447824606390649851329148988604057875237) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33213249058444057694576662917248447824606390649851329148988604057875237 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33213249058444057694576662917248447824606390649851329148988604057875237 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G021082F02AtanDown ^ 2)) * q11EdgeS000G021082F02AtanH3)) = q11EdgeS000G021082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082F02AtanDown ^ 2) 2 3 q11EdgeS000G021082F02AtanH3 q11EdgeS000G021082F02AtanH2 q11EdgeS000G021082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9da54dda7bc3812c : q11EdgeS000G021082F02AtanH1 = N3.frac (12547695670859822618893796066977510274556758963500272166156567182993912149844418481156023414729) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G021082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082F02AtanH1_exact : hsum (-q11EdgeS000G021082F02AtanDown ^ 2) 1 5 = q11EdgeS000G021082F02AtanH1 := by
  have hBridge1 : q11EdgeS000G021082F02AtanDown = N3.frac (2115551211) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2115551211 : Int) * (2115551211 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (4475556926363566521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G021082F02AtanDown * q11EdgeS000G021082F02AtanDown) = N3.frac (4475556926363566521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F02AtanDown ^ 2) = (q11EdgeS000G021082F02AtanDown * q11EdgeS000G021082F02AtanDown) := pow_two q11EdgeS000G021082F02AtanDown
  have hBridge8 : (q11EdgeS000G021082F02AtanDown ^ 2) = N3.frac (4475556926363566521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082F02AtanDown ^ 2)) = N3.frac (-4475556926363566521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4475556926363566521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082F02AtanH1 = N3.frac (12547695670859822618893796066977510274556758963500272166156567182993912149844418481156023414729) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9da54dda7bc3812c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082F02AtanH2 = N3.frac (33213249058444057694576662917248447824606390649851329148988604057875237) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c7088bf1b1556b63
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-4475556926363566521 : Int) * (33213249058444057694576662917248447824606390649851329148988604057875237 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-148647786870557506609791208086399173428780493965045920685995009692218899245209644568140477 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G021082F02AtanDown ^ 2)) * q11EdgeS000G021082F02AtanH2) = N3.frac (-148647786870557506609791208086399173428780493965045920685995009692218899245209644568140477) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-148647786870557506609791208086399173428780493965045920685995009692218899245209644568140477 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12547695670859822618893796066977510274556758963500272166156567182993912149844418481156023414729 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G021082F02AtanDown ^ 2)) * q11EdgeS000G021082F02AtanH2)) = N3.frac (12547695670859822618893796066977510274556758963500272166156567182993912149844418481156023414729) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12547695670859822618893796066977510274556758963500272166156567182993912149844418481156023414729 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12547695670859822618893796066977510274556758963500272166156567182993912149844418481156023414729 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G021082F02AtanDown ^ 2)) * q11EdgeS000G021082F02AtanH2)) = q11EdgeS000G021082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082F02AtanDown ^ 2) 1 4 q11EdgeS000G021082F02AtanH2 q11EdgeS000G021082F02AtanH1 q11EdgeS000G021082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_16de53b090924bef : q11EdgeS000G021082F02AtanH0 = N3.frac (948092054791985616439611488124960966823964531808723154254182635903999268329981598469169022155835325758291438829195157) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G021082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082F02AtanH0_exact : hsum (-q11EdgeS000G021082F02AtanDown ^ 2) 0 6 = q11EdgeS000G021082F02AtanH0 := by
  have hBridge1 : q11EdgeS000G021082F02AtanDown = N3.frac (2115551211) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2115551211 : Int) * (2115551211 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (4475556926363566521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G021082F02AtanDown * q11EdgeS000G021082F02AtanDown) = N3.frac (4475556926363566521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082F02AtanDown ^ 2) = (q11EdgeS000G021082F02AtanDown * q11EdgeS000G021082F02AtanDown) := pow_two q11EdgeS000G021082F02AtanDown
  have hBridge8 : (q11EdgeS000G021082F02AtanDown ^ 2) = N3.frac (4475556926363566521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082F02AtanDown ^ 2)) = N3.frac (-4475556926363566521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4475556926363566521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082F02AtanH0 = N3.frac (948092054791985616439611488124960966823964531808723154254182635903999268329981598469169022155835325758291438829195157) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_16de53b090924bef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082F02AtanH1 = N3.frac (12547695670859822618893796066977510274556758963500272166156567182993912149844418481156023414729) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9da54dda7bc3812c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-4475556926363566521 : Int) * (12547695670859822618893796066977510274556758963500272166156567182993912149844418481156023414729 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-18719308756539605852914284744740360766694386851656193323174135663411796670031867986759602332956848618047187562603 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G021082F02AtanDown ^ 2)) * q11EdgeS000G021082F02AtanH1) = N3.frac (-18719308756539605852914284744740360766694386851656193323174135663411796670031867986759602332956848618047187562603) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-18719308756539605852914284744740360766694386851656193323174135663411796670031867986759602332956848618047187562603 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (948092054791985616439611488124960966823964531808723154254182635903999268329981598469169022155835325758291438829195157 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G021082F02AtanDown ^ 2)) * q11EdgeS000G021082F02AtanH1)) = N3.frac (948092054791985616439611488124960966823964531808723154254182635903999268329981598469169022155835325758291438829195157) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (948092054791985616439611488124960966823964531808723154254182635903999268329981598469169022155835325758291438829195157 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (948092054791985616439611488124960966823964531808723154254182635903999268329981598469169022155835325758291438829195157 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G021082F02AtanDown ^ 2)) * q11EdgeS000G021082F02AtanH1)) = q11EdgeS000G021082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082F02AtanDown ^ 2) 0 5 q11EdgeS000G021082F02AtanH1 q11EdgeS000G021082F02AtanH0 q11EdgeS000G021082F02AtanH1_exact hBridge33
theorem q11EdgeS000G021082F02AtanP0_exact : (q11EdgeS000G021082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G021082F02AtanP0 := by
  have hBridge1 : q11EdgeS000G021082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G021082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3b5c52113e5f987d : q11EdgeS000G021082F02AtanP1 = N3.frac (4475556926363566521) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G021082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082F02AtanP1_exact : (q11EdgeS000G021082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G021082F02AtanP1 := by
  have hBridge1 : q11EdgeS000G021082F02AtanP1 = N3.frac (4475556926363566521) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_3b5c52113e5f987d
  have hBridge2 : q11EdgeS000G021082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G021082F02AtanDown = N3.frac (2115551211) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2115551211 : Int) * (2115551211 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (4475556926363566521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G021082F02AtanDown * q11EdgeS000G021082F02AtanDown) = N3.frac (4475556926363566521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082F02AtanDown ^ 2) = (q11EdgeS000G021082F02AtanDown * q11EdgeS000G021082F02AtanDown) := pow_two q11EdgeS000G021082F02AtanDown
  have hBridge10 : (q11EdgeS000G021082F02AtanDown ^ 2) = N3.frac (4475556926363566521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4475556926363566521 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (4475556926363566521 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082F02AtanP0 * (q11EdgeS000G021082F02AtanDown ^ 2)) = N3.frac (4475556926363566521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4475556926363566521 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (4475556926363566521 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082F02AtanP0 * (q11EdgeS000G021082F02AtanDown ^ 2)) = q11EdgeS000G021082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082F02AtanDown ^ 2) 0 q11EdgeS000G021082F02AtanP0 q11EdgeS000G021082F02AtanP1 q11EdgeS000G021082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_521ca2a469523216 : q11EdgeS000G021082F02AtanP2 = N3.frac (20030609801120894798378729507192043441) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G021082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082F02AtanP2_exact : (q11EdgeS000G021082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G021082F02AtanP2 := by
  have hBridge1 : q11EdgeS000G021082F02AtanP2 = N3.frac (20030609801120894798378729507192043441) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_521ca2a469523216
  have hBridge2 : q11EdgeS000G021082F02AtanP1 = N3.frac (4475556926363566521) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_3b5c52113e5f987d
  have hBridge3 : q11EdgeS000G021082F02AtanDown = N3.frac (2115551211) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2115551211 : Int) * (2115551211 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (4475556926363566521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G021082F02AtanDown * q11EdgeS000G021082F02AtanDown) = N3.frac (4475556926363566521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082F02AtanDown ^ 2) = (q11EdgeS000G021082F02AtanDown * q11EdgeS000G021082F02AtanDown) := pow_two q11EdgeS000G021082F02AtanDown
  have hBridge10 : (q11EdgeS000G021082F02AtanDown ^ 2) = N3.frac (4475556926363566521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4475556926363566521 : Int) * (4475556926363566521 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (20030609801120894798378729507192043441 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082F02AtanP1 * (q11EdgeS000G021082F02AtanDown ^ 2)) = N3.frac (20030609801120894798378729507192043441) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20030609801120894798378729507192043441 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (20030609801120894798378729507192043441 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082F02AtanP1 * (q11EdgeS000G021082F02AtanDown ^ 2)) = q11EdgeS000G021082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082F02AtanDown ^ 2) 1 q11EdgeS000G021082F02AtanP1 q11EdgeS000G021082F02AtanP2 q11EdgeS000G021082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0c140ff3f588d278 : q11EdgeS000G021082F02AtanP3 = N3.frac (89648134434692562397103322039247467961790278078725238761) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G021082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082F02AtanP3_exact : (q11EdgeS000G021082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G021082F02AtanP3 := by
  have hBridge1 : q11EdgeS000G021082F02AtanP3 = N3.frac (89648134434692562397103322039247467961790278078725238761) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_0c140ff3f588d278
  have hBridge2 : q11EdgeS000G021082F02AtanP2 = N3.frac (20030609801120894798378729507192043441) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_521ca2a469523216
  have hBridge3 : q11EdgeS000G021082F02AtanDown = N3.frac (2115551211) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2115551211 : Int) * (2115551211 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (4475556926363566521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G021082F02AtanDown * q11EdgeS000G021082F02AtanDown) = N3.frac (4475556926363566521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082F02AtanDown ^ 2) = (q11EdgeS000G021082F02AtanDown * q11EdgeS000G021082F02AtanDown) := pow_two q11EdgeS000G021082F02AtanDown
  have hBridge10 : (q11EdgeS000G021082F02AtanDown ^ 2) = N3.frac (4475556926363566521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20030609801120894798378729507192043441 : Int) * (4475556926363566521 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (89648134434692562397103322039247467961790278078725238761 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082F02AtanP2 * (q11EdgeS000G021082F02AtanDown ^ 2)) = N3.frac (89648134434692562397103322039247467961790278078725238761) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (89648134434692562397103322039247467961790278078725238761 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (89648134434692562397103322039247467961790278078725238761 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082F02AtanP2 * (q11EdgeS000G021082F02AtanDown ^ 2)) = q11EdgeS000G021082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082F02AtanDown ^ 2) 2 q11EdgeS000G021082F02AtanP2 q11EdgeS000G021082F02AtanP3 q11EdgeS000G021082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_766a2ec9d9266d0b : q11EdgeS000G021082F02AtanP4 = N3.frac (401225329004760452667604411905652724335705409799631767920501907857231120481) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G021082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082F02AtanP4_exact : (q11EdgeS000G021082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G021082F02AtanP4 := by
  have hBridge1 : q11EdgeS000G021082F02AtanP4 = N3.frac (401225329004760452667604411905652724335705409799631767920501907857231120481) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_766a2ec9d9266d0b
  have hBridge2 : q11EdgeS000G021082F02AtanP3 = N3.frac (89648134434692562397103322039247467961790278078725238761) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_0c140ff3f588d278
  have hBridge3 : q11EdgeS000G021082F02AtanDown = N3.frac (2115551211) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2115551211 : Int) * (2115551211 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (4475556926363566521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G021082F02AtanDown * q11EdgeS000G021082F02AtanDown) = N3.frac (4475556926363566521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082F02AtanDown ^ 2) = (q11EdgeS000G021082F02AtanDown * q11EdgeS000G021082F02AtanDown) := pow_two q11EdgeS000G021082F02AtanDown
  have hBridge10 : (q11EdgeS000G021082F02AtanDown ^ 2) = N3.frac (4475556926363566521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (89648134434692562397103322039247467961790278078725238761 : Int) * (4475556926363566521 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (401225329004760452667604411905652724335705409799631767920501907857231120481 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082F02AtanP3 * (q11EdgeS000G021082F02AtanDown ^ 2)) = N3.frac (401225329004760452667604411905652724335705409799631767920501907857231120481) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (401225329004760452667604411905652724335705409799631767920501907857231120481 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (401225329004760452667604411905652724335705409799631767920501907857231120481 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082F02AtanP3 * (q11EdgeS000G021082F02AtanDown ^ 2)) = q11EdgeS000G021082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082F02AtanDown ^ 2) 3 q11EdgeS000G021082F02AtanP3 q11EdgeS000G021082F02AtanP4 q11EdgeS000G021082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_569ae7585019895f : q11EdgeS000G021082F02AtanP5 = N3.frac (1795706800259756427910733251747247014392224237145314683087958360050580843664996084572209016601) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G021082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082F02AtanP5_exact : (q11EdgeS000G021082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G021082F02AtanP5 := by
  have hBridge1 : q11EdgeS000G021082F02AtanP5 = N3.frac (1795706800259756427910733251747247014392224237145314683087958360050580843664996084572209016601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_569ae7585019895f
  have hBridge2 : q11EdgeS000G021082F02AtanP4 = N3.frac (401225329004760452667604411905652724335705409799631767920501907857231120481) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_766a2ec9d9266d0b
  have hBridge3 : q11EdgeS000G021082F02AtanDown = N3.frac (2115551211) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2115551211 : Int) * (2115551211 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (4475556926363566521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G021082F02AtanDown * q11EdgeS000G021082F02AtanDown) = N3.frac (4475556926363566521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082F02AtanDown ^ 2) = (q11EdgeS000G021082F02AtanDown * q11EdgeS000G021082F02AtanDown) := pow_two q11EdgeS000G021082F02AtanDown
  have hBridge10 : (q11EdgeS000G021082F02AtanDown ^ 2) = N3.frac (4475556926363566521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (401225329004760452667604411905652724335705409799631767920501907857231120481 : Int) * (4475556926363566521 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (1795706800259756427910733251747247014392224237145314683087958360050580843664996084572209016601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082F02AtanP4 * (q11EdgeS000G021082F02AtanDown ^ 2)) = N3.frac (1795706800259756427910733251747247014392224237145314683087958360050580843664996084572209016601) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1795706800259756427910733251747247014392224237145314683087958360050580843664996084572209016601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (1795706800259756427910733251747247014392224237145314683087958360050580843664996084572209016601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082F02AtanP4 * (q11EdgeS000G021082F02AtanDown ^ 2)) = q11EdgeS000G021082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082F02AtanDown ^ 2) 4 q11EdgeS000G021082F02AtanP4 q11EdgeS000G021082F02AtanP5 q11EdgeS000G021082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a123d1bd976ccfab : q11EdgeS000G021082F02AtanP6 = N3.frac (8036788007620710354115383455398785563592704633450997493694608136304485363144251511430559327314794333976456815121) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G021082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082F02AtanP6_exact : (q11EdgeS000G021082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G021082F02AtanP6 := by
  have hBridge1 : q11EdgeS000G021082F02AtanP6 = N3.frac (8036788007620710354115383455398785563592704633450997493694608136304485363144251511430559327314794333976456815121) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_a123d1bd976ccfab
  have hBridge2 : q11EdgeS000G021082F02AtanP5 = N3.frac (1795706800259756427910733251747247014392224237145314683087958360050580843664996084572209016601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_569ae7585019895f
  have hBridge3 : q11EdgeS000G021082F02AtanDown = N3.frac (2115551211) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2115551211 : Int) * (2115551211 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (4475556926363566521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G021082F02AtanDown * q11EdgeS000G021082F02AtanDown) = N3.frac (4475556926363566521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082F02AtanDown ^ 2) = (q11EdgeS000G021082F02AtanDown * q11EdgeS000G021082F02AtanDown) := pow_two q11EdgeS000G021082F02AtanDown
  have hBridge10 : (q11EdgeS000G021082F02AtanDown ^ 2) = N3.frac (4475556926363566521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1795706800259756427910733251747247014392224237145314683087958360050580843664996084572209016601 : Int) * (4475556926363566521 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (8036788007620710354115383455398785563592704633450997493694608136304485363144251511430559327314794333976456815121 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082F02AtanP5 * (q11EdgeS000G021082F02AtanDown ^ 2)) = N3.frac (8036788007620710354115383455398785563592704633450997493694608136304485363144251511430559327314794333976456815121) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8036788007620710354115383455398785563592704633450997493694608136304485363144251511430559327314794333976456815121 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (8036788007620710354115383455398785563592704633450997493694608136304485363144251511430559327314794333976456815121 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082F02AtanP5 * (q11EdgeS000G021082F02AtanDown ^ 2)) = q11EdgeS000G021082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082F02AtanDown ^ 2) 5 q11EdgeS000G021082F02AtanP5 q11EdgeS000G021082F02AtanP6 q11EdgeS000G021082F02AtanP5_exact hBridge19
def q11EdgeS000G021082F02AtanSeries : QI := ⟨((1970139927333514690776576227570725221739486863794443211092256335544280558260016983606251615108359421481604425447200721369368334096879570344273354384101 : Rat) / (5005 * 2 ^ 494)), ((1970139927566335670942945039843206807477821160351961104902282327594302623369737380221301930243848386389566131343159270317569585436619752691145890372891 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS000G021082F02AtanShifted : QI := ⟨((1970139927333514690776576227570725221739486863794443211092256335544280558260016983606251615108359421481604425447200721369368334096879570344273354384101 : Rat) / (5005 * 2 ^ 494)), ((1970139927566335670942945039843206807477821160351961104902282327594302623369737380221301930243848386389566131343159270317569585436619752691145890372891 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS000G021082F02AtanPositive : QI := ⟨((7632008167979676192113642889118999158282647634577636453259458430807850534080997036400059513422463233083697761705347935504362718045242229319974372351545897637302650257 : Rat) / (95462799072265625 * 2 ^ 494)), ((7632008167984116899920159835657697763517369970852853930935153591045827177084175117873758418063047902938953658523329267647128782258767155758069198140384564899248716399 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS000G021082F02AtanValue : QI := ⟨((1718646788409 : Rat) / 1099511627776), ((1718646788411 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_70afa8897d0410ed : q11EdgeS000G021082F02AtanSeries.lo = N3.frac (1970139927333514690776576227570725221739486863794443211092256335544280558260016983606251615108359421481604425447200721369368334096879570344273354384101) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G021082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0185f736e2f61ca5 : q11EdgeS000G021082F02AtanSeries.hi = N3.frac (1970139927566335670942945039843206807477821160351961104902282327594302623369737380221301930243848386389566131343159270317569585436619752691145890372891) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G021082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082F02AtanSeries_exact : atser q11EdgeS000G021082F02AtanRatio = q11EdgeS000G021082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G021082F02AtanRatio q11EdgeS000G021082F02AtanDown q11EdgeS000G021082F02AtanUp q11EdgeS000G021082F02AtanH0 q11EdgeS000G021082F02AtanP6 q11EdgeS000G021082F02AtanSeries
    q11EdgeS000G021082F02AtanDown_exact q11EdgeS000G021082F02AtanUp_exact q11EdgeS000G021082F02AtanH0_exact q11EdgeS000G021082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082F02AtanDown = N3.frac (2115551211) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G021082F02AtanUp = N3.frac (8462204845) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G021082F02AtanH0 = N3.frac (948092054791985616439611488124960966823964531808723154254182635903999268329981598469169022155835325758291438829195157) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_16de53b090924bef
  have hBridge7 : q11EdgeS000G021082F02AtanP6 = N3.frac (8036788007620710354115383455398785563592704633450997493694608136304485363144251511430559327314794333976456815121) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_a123d1bd976ccfab
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (2115551211 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2115551211 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G021082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (2115551211 : Int) * (948092054791985616439611488124960966823964531808723154254182635903999268329981598469169022155835325758291438829195157 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (2005737294654663523953401592072273292692168989088992289346175877201877731858606518249166270985463254124532946706036236546685127 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G021082F02AtanDown * q11EdgeS000G021082F02AtanH0) = N3.frac (2005737294654663523953401592072273292692168989088992289346175877201877731858606518249166270985463254124532946706036236546685127) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2115551211 : Int) * (8036788007620710354115383455398785563592704633450997493694608136304485363144251511430559327314794333976456815121 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (17002236602072271018329038302798265286987863798062568856943593106929407074731596052695500127308158531459831660718434661531 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G021082F02AtanDown * q11EdgeS000G021082F02AtanP6) = N3.frac (17002236602072271018329038302798265286987863798062568856943593106929407074731596052695500127308158531459831660718434661531) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (17002236602072271018329038302798265286987863798062568856943593106929407074731596052695500127308158531459831660718434661531 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (17002236602072271018329038302798265286987863798062568856943593106929407074731596052695500127308158531459831660718434661531 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G021082F02AtanDown * q11EdgeS000G021082F02AtanP6) / (13 : Rat)) = N3.frac (17002236602072271018329038302798265286987863798062568856943593106929407074731596052695500127308158531459831660718434661531) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((2005737294654663523953401592072273292692168989088992289346175877201877731858606518249166270985463254124532946706036236546685127 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (17002236602072271018329038302798265286987863798062568856943593106929407074731596052695500127308158531459831660718434661531 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (1970139927333514690776576227570725221739486863794443211092256335544280558260016983606251615108359421481604425447200721369368334096879570344273354384101 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G021082F02AtanDown * q11EdgeS000G021082F02AtanH0) - ((q11EdgeS000G021082F02AtanDown * q11EdgeS000G021082F02AtanP6) / (13 : Rat))) = N3.frac (1970139927333514690776576227570725221739486863794443211092256335544280558260016983606251615108359421481604425447200721369368334096879570344273354384101) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((2005737294654663523953401592072273292692168989088992289346175877201877731858606518249166270985463254124532946706036236546685127 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (17002236602072271018329038302798265286987863798062568856943593106929407074731596052695500127308158531459831660718434661531 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (1970139927333514690776576240662447405335135547907802704246920606524935682768195003452818307444002869024933386022735819396650403320949949097468043762971 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G021082F02AtanDown * q11EdgeS000G021082F02AtanH0) + ((q11EdgeS000G021082F02AtanDown * q11EdgeS000G021082F02AtanP6) / (13 : Rat))) = N3.frac (1970139927333514690776576240662447405335135547907802704246920606524935682768195003452818307444002869024933386022735819396650403320949949097468043762971) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((8462204845 : Int) * 274877906944 - (2115551211 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G021082F02AtanUp - q11EdgeS000G021082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1970139927333514690776576240662447405335135547907802704246920606524935682768195003452818307444002869024933386022735819396650403320949949097468043762971 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (1970139927566335670942945039843206807477821160351961104902282327594302623369737380221301930243848386389566131343159270317569585436619752691145890372891 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G021082F02AtanDown * q11EdgeS000G021082F02AtanH0) + ((q11EdgeS000G021082F02AtanDown * q11EdgeS000G021082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G021082F02AtanUp - q11EdgeS000G021082F02AtanDown)) = N3.frac (1970139927566335670942945039843206807477821160351961104902282327594302623369737380221301930243848386389566131343159270317569585436619752691145890372891) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G021082F02AtanSeries.lo = N3.frac (1970139927333514690776576227570725221739486863794443211092256335544280558260016983606251615108359421481604425447200721369368334096879570344273354384101) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_70afa8897d0410ed
  have hBridge52 : q11EdgeS000G021082F02AtanSeries.hi = N3.frac (1970139927566335670942945039843206807477821160351961104902282327594302623369737380221301930243848386389566131343159270317569585436619752691145890372891) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0185f736e2f61ca5
  have hInt53 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1970139927333514690776576227570725221739486863794443211092256335544280558260016983606251615108359421481604425447200721369368334096879570344273354384101 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (1970139927333514690776576227570725221739486863794443211092256335544280558260016983606251615108359421481604425447200721369368334096879570344273354384101 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G021082F02AtanDown * q11EdgeS000G021082F02AtanH0) - ((q11EdgeS000G021082F02AtanDown * q11EdgeS000G021082F02AtanP6) / (13 : Rat))) = q11EdgeS000G021082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1970139927566335670942945039843206807477821160351961104902282327594302623369737380221301930243848386389566131343159270317569585436619752691145890372891 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (1970139927566335670942945039843206807477821160351961104902282327594302623369737380221301930243848386389566131343159270317569585436619752691145890372891 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G021082F02AtanDown * q11EdgeS000G021082F02AtanH0) + ((q11EdgeS000G021082F02AtanDown * q11EdgeS000G021082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G021082F02AtanUp - q11EdgeS000G021082F02AtanDown)) = q11EdgeS000G021082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_28397237872a2d0c : q11EdgeS000G021082F02AtanShifted.lo = N3.frac (1970139927333514690776576227570725221739486863794443211092256335544280558260016983606251615108359421481604425447200721369368334096879570344273354384101) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G021082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b16e3e5bcb0234be : q11EdgeS000G021082F02AtanShifted.hi = N3.frac (1970139927566335670942945039843206807477821160351961104902282327594302623369737380221301930243848386389566131343159270317569585436619752691145890372891) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G021082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082F02AtanShifted_exact : atanS q11EdgeS000G021082F02AtanReduced = q11EdgeS000G021082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G021082F02AtanReduced q11EdgeS000G021082F02AtanRatio q11EdgeS000G021082F02AtanIndex q11EdgeS000G021082F02AtanSeries q11EdgeS000G021082F02AtanShifted
    q11EdgeS000G021082F02AtanIndex_exact q11EdgeS000G021082F02AtanRatio_exact q11EdgeS000G021082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082F02AtanSeries.lo = N3.frac (1970139927333514690776576227570725221739486863794443211092256335544280558260016983606251615108359421481604425447200721369368334096879570344273354384101) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_70afa8897d0410ed
  have hBridge5 : q11EdgeS000G021082F02AtanSeries.hi = N3.frac (1970139927566335670942945039843206807477821160351961104902282327594302623369737380221301930243848386389566131343159270317569585436619752691145890372891) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0185f736e2f61ca5
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (1970139927333514690776576227570725221739486863794443211092256335544280558260016983606251615108359421481604425447200721369368334096879570344273354384101 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (1970139927333514690776576227570725221739486863794443211092256335544280558260016983606251615108359421481604425447200721369368334096879570344273354384101 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G021082F02AtanSeries.lo) = N3.frac (1970139927333514690776576227570725221739486863794443211092256335544280558260016983606251615108359421481604425447200721369368334096879570344273354384101) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (1970139927566335670942945039843206807477821160351961104902282327594302623369737380221301930243848386389566131343159270317569585436619752691145890372891 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (1970139927566335670942945039843206807477821160351961104902282327594302623369737380221301930243848386389566131343159270317569585436619752691145890372891 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G021082F02AtanSeries.hi) = N3.frac (1970139927566335670942945039843206807477821160351961104902282327594302623369737380221301930243848386389566131343159270317569585436619752691145890372891) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G021082F02AtanShifted.lo = N3.frac (1970139927333514690776576227570725221739486863794443211092256335544280558260016983606251615108359421481604425447200721369368334096879570344273354384101) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_28397237872a2d0c
  have hBridge17 : q11EdgeS000G021082F02AtanShifted.hi = N3.frac (1970139927566335670942945039843206807477821160351961104902282327594302623369737380221301930243848386389566131343159270317569585436619752691145890372891) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b16e3e5bcb0234be
  have hInt18 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1970139927333514690776576227570725221739486863794443211092256335544280558260016983606251615108359421481604425447200721369368334096879570344273354384101 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (1970139927333514690776576227570725221739486863794443211092256335544280558260016983606251615108359421481604425447200721369368334096879570344273354384101 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G021082F02AtanSeries.lo) = q11EdgeS000G021082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1970139927566335670942945039843206807477821160351961104902282327594302623369737380221301930243848386389566131343159270317569585436619752691145890372891 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (1970139927566335670942945039843206807477821160351961104902282327594302623369737380221301930243848386389566131343159270317569585436619752691145890372891 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G021082F02AtanSeries.hi) = q11EdgeS000G021082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G021082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_381df532315c48a5 : q11EdgeS000G021082F02AtanPositive.lo = N3.frac (7632008167979676192113642889118999158282647634577636453259458430807850534080997036400059513422463233083697761705347935504362718045242229319974372351545897637302650257) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G021082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_57dd9323fa1c933f : q11EdgeS000G021082F02AtanPositive.hi = N3.frac (7632008167984116899920159835657697763517369970852853930935153591045827177084175117873758418063047902938953658523329267647128782258767155758069198140384564899248716399) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G021082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082F02AtanPositive_exact : atanP q11EdgeS000G021082F02AtanMagnitude = q11EdgeS000G021082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G021082F02AtanMagnitude q11EdgeS000G021082F02AtanReduced q11EdgeS000G021082F02AtanShifted q11EdgeS000G021082F02AtanPositive
    q11EdgeS000G021082F02AtanReduced_exact q11EdgeS000G021082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082F02AtanMagnitude = N3.frac (1533449717631894540941) (11801935787500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11801935787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11801935787499999999 rfl
  have hInt7 : (1 : Int) * 11801935787500000000 < (1533449717631894540941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1521647781844394540940 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G021082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G021082F02AtanShifted.lo = N3.frac (1970139927333514690776576227570725221739486863794443211092256335544280558260016983606251615108359421481604425447200721369368334096879570344273354384101) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_28397237872a2d0c
  have hBridge24 : q11EdgeS000G021082F02AtanShifted.hi = N3.frac (1970139927566335670942945039843206807477821160351961104902282327594302623369737380221301930243848386389566131343159270317569585436619752691145890372891) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b16e3e5bcb0234be
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (1970139927566335670942945039843206807477821160351961104902282327594302623369737380221301930243848386389566131343159270317569585436619752691145890372891 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7632008167979676192113642889118999158282647634577636453259458430807850534080997036400059513422463233083697761705347935504362718045242229319974372351545897637302650257 : Int) * 100000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G021082F02AtanShifted.hi) = N3.frac (7632008167979676192113642889118999158282647634577636453259458430807850534080997036400059513422463233083697761705347935504362718045242229319974372351545897637302650257) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (1970139927333514690776576227570725221739486863794443211092256335544280558260016983606251615108359421481604425447200721369368334096879570344273354384101 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7632008167984116899920159835657697763517369970852853930935153591045827177084175117873758418063047902938953658523329267647128782258767155758069198140384564899248716399 : Int) * 200000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G021082F02AtanShifted.lo) = N3.frac (7632008167984116899920159835657697763517369970852853930935153591045827177084175117873758418063047902938953658523329267647128782258767155758069198140384564899248716399) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G021082F02AtanPositive.lo = N3.frac (7632008167979676192113642889118999158282647634577636453259458430807850534080997036400059513422463233083697761705347935504362718045242229319974372351545897637302650257) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_381df532315c48a5
  have hBridge46 : q11EdgeS000G021082F02AtanPositive.hi = N3.frac (7632008167984116899920159835657697763517369970852853930935153591045827177084175117873758418063047902938953658523329267647128782258767155758069198140384564899248716399) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_57dd9323fa1c933f
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (7632008167979676192113642889118999158282647634577636453259458430807850534080997036400059513422463233083697761705347935504362718045242229319974372351545897637302650257 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7632008167979676192113642889118999158282647634577636453259458430807850534080997036400059513422463233083697761705347935504362718045242229319974372351545897637302650257 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G021082F02AtanShifted.hi) = q11EdgeS000G021082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (7632008167984116899920159835657697763517369970852853930935153591045827177084175117873758418063047902938953658523329267647128782258767155758069198140384564899248716399 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7632008167984116899920159835657697763517369970852853930935153591045827177084175117873758418063047902938953658523329267647128782258767155758069198140384564899248716399 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G021082F02AtanShifted.lo) = q11EdgeS000G021082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G021082F02AtanValue_exact : atanI q11EdgeS000G021082F02AtanArgument = q11EdgeS000G021082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G021082F02AtanArgument q11EdgeS000G021082F02AtanMagnitude q11EdgeS000G021082F02AtanPositive q11EdgeS000G021082F02AtanValue
    q11EdgeS000G021082F02AtanMagnitude_exact q11EdgeS000G021082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082F02AtanArgument = N3.frac (1533449717631894540941) (11801935787500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11801935787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11801935787499999999 rfl
  have hInt7 : (0 : Int) * 11801935787500000000 ≤ (1533449717631894540941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1533449717631894540941 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G021082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G021082F02AtanPositive.lo = N3.frac (7632008167979676192113642889118999158282647634577636453259458430807850534080997036400059513422463233083697761705347935504362718045242229319974372351545897637302650257) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_381df532315c48a5
  have hBridge10 : q11EdgeS000G021082F02AtanPositive.hi = N3.frac (7632008167984116899920159835657697763517369970852853930935153591045827177084175117873758418063047902938953658523329267647128782258767155758069198140384564899248716399) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_57dd9323fa1c933f
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1718646788409 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) ≤ (7632008167979676192113642889118999158282647634577636453259458430807850534080997036400059513422463233083697761705347935504362718045242229319974372351545897637302650257 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4354189140714975066265056915125880268336572789416423095847337510143207525970307758424718479111972931098589289664671575989979758956614469077162955565709442032894738432 rfl
  have hInt13 : (7632008167979676192113642889118999158282647634577636453259458430807850534080997036400059513422463233083697761705347935504362718045242229319974372351545897637302650257 : Int) * 1099511627776 < ((1718646788409 : Int)+1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 528420701263631533130222502097493906748343993095508344793312672020850459277481906794697785210769980043577519792403470132431840504272364659706522834290557967105261567 rfl
  have hBridge14 : (rdn q11EdgeS000G021082F02AtanPositive.lo) = N3.frac (1718646788409) 1099511627776 := root129_rdn_cert (1718646788409 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1718646788411 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (7632008167984116899920159835657697763517369970852853930935153591045827177084175117873758418063047902938953658523329267647128782258767155758069198140384564899248716399 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4354189167557406816563449916192896606601677614513018320829537609071523043073949666282752799693199439317775770881221816453301262196027234669439770998469607343075098623 rfl
  have hInt17 : (7632008167984116899920159835657697763517369970852853930935153591045827177084175117873758418063047902938953658523329267647128782258767155758069198140384564899248716399 : Int) * 1099511627776 ≤ (1718646788411 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 528420674421199782831829501030477568483239167998913119811112573092534942173839998936663464629543471824391038575853229669110337264859599067429707401530392656924901376 rfl
  have hBridge18 : (rup q11EdgeS000G021082F02AtanPositive.hi) = N3.frac (1718646788411) 1099511627776 := root129_rup_cert (1718646788411 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G021082F02AtanValue.lo = N3.frac (1718646788409) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G021082F02AtanValue.hi = N3.frac (1718646788411) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1718646788409 : Int) * 1099511627776 = (1718646788409 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G021082F02AtanPositive.lo) = q11EdgeS000G021082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1718646788411 : Int) * 1099511627776 = (1718646788411 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G021082F02AtanPositive.hi) = q11EdgeS000G021082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G021082F02 : EV := ⟨⟨((203099296717 : Rat) / 68719476736), ((3249588747579 : Rat) / 1099511627776)⟩, ⟨((437173629277 : Rat) / 274877906944), ((3497389034259 : Rat) / 2199023255552)⟩, ⟨((1718646788409 : Rat) / 1099511627776), ((1718646788411 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G021082F02AtU_exact : edge q11EdgeS000G021082F02U q11EdgeS000G021082Y = q11EdgeS000G021082F02 := by
  refine q11Edge082_exact q11EdgeS000G021082F02U q11EdgeS000G021082Y q11EdgeS000G021082F02LogArgument q11EdgeS000G021082F02AtanArgument q11EdgeS000G021082F02LogValue q11EdgeS000G021082F02AtanValue q11EdgeS000G021082F02
    q11EdgeS000G021082F02LogArgument_exact q11EdgeS000G021082F02AtanArgument_exact q11EdgeS000G021082F02LogValue_exact q11EdgeS000G021082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082F02U = N3.frac (1533449717631894540941) (312584993459824045000) := rfl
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
  have hInt18 : (0 : Int) * 312584993459824045000 ≤ (1533449717631894540941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1533449717631894540941 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G021082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62516998691964809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62516998691964808 rfl
  have hInt22 : (0 : Int) * 62516998691964809 ≤ (2360387157500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2360387157500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G021082F02LogValue.lo = N3.frac (437173629277) (137438953472) := rfl
  have hBridge25 : q11EdgeS000G021082F02LogValue.hi = N3.frac (3497389034259) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (437173629277 : Int) * (274877906944 : Int) = (437173629277 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082F02LogValue.lo) = N3.frac (437173629277) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3497389034259 : Int) * (2199023255552 : Int) = (3497389034259 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082F02LogValue.hi) = N3.frac (3497389034259) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G021082F02AtanValue.lo = N3.frac (1718646788409) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G021082F02AtanValue.hi = N3.frac (1718646788411) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((437173629277 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (162295722333 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082F02LogValue.lo) - (1 : Rat)) = N3.frac (162295722333) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (85922708744340362444123668480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1533449717631894540941 : Int) * (162295722333 : Int) * (85922708744340362444123668480000 : Int) = (248872329584403210721299036535353 : Int) * 312584993459824045000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS000G021082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082F02LogValue.lo) - (1 : Rat))) = N3.frac (248872329584403210721299036535353) (85922708744340362444123668480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62516998691964809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2148067718608509061103091712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2360387157500000 : Int) * (1718646788409 : Int) * (2148067718608509061103091712 : Int) = (126770993988725733044296875 : Int) * 62516998691964809 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G021082Y * q11EdgeS000G021082F02AtanValue.lo) = N3.frac (126770993988725733044296875) (2148067718608509061103091712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (85922708744340362444123668480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2148067718608509061103091712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (85922708744340362444123668480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((248872329584403210721299036535353 : Int) * 2148067718608509061103091712 + (126770993988725733044296875 : Int) * 85922708744340362444123668480000) * (85922708744340362444123668480000 : Int) = (253943169343952240043070911535353 : Int) * 85922708744340362444123668480000 * 2148067718608509061103091712 := rfl
  have hBridge57 : ((q11EdgeS000G021082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082F02AtanValue.lo)) = N3.frac (253943169343952240043070911535353) (85922708744340362444123668480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3497389034259 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1298365778707 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082F02LogValue.hi) - (1 : Rat)) = N3.frac (1298365778707) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (687381669954722899552989347840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1533449717631894540941 : Int) * (1298365778707 : Int) * (687381669954722899552989347840000 : Int) = (1990978636741164023628563757543287 : Int) * 312584993459824045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G021082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082F02LogValue.hi) - (1 : Rat))) = N3.frac (1990978636741164023628563757543287) (687381669954722899552989347840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62516998691964809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2148067718608509061103091712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2360387157500000 : Int) * (1718646788411 : Int) * (2148067718608509061103091712 : Int) = (126770993988873257241640625 : Int) * 62516998691964809 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G021082Y * q11EdgeS000G021082F02AtanValue.hi) = N3.frac (126770993988873257241640625) (2148067718608509061103091712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (687381669954722899552989347840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2148067718608509061103091712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (687381669954722899552989347840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1990978636741164023628563757543287 : Int) * 2148067718608509061103091712 + (126770993988873257241640625 : Int) * 687381669954722899552989347840000) * (687381669954722899552989347840000 : Int) = (2031545354817603465945888757543287 : Int) * 687381669954722899552989347840000 * 2148067718608509061103091712 := rfl
  have hBridge77 : ((q11EdgeS000G021082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082F02AtanValue.hi)) = N3.frac (2031545354817603465945888757543287) (687381669954722899552989347840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (85922708744340362444123668480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3249588747472 : Int) * 85922708744340362444123668480000 ≤ (253943169343952240043070911535353 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42889207304045849439106318204928 rfl
  have hInt80 : (253943169343952240043070911535353 : Int) * 1099511627776 < ((3249588747472 : Int)+1) * 85922708744340362444123668480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43033501440294513005017350275071 rfl
  have hBridge81 : (rdn ((q11EdgeS000G021082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082F02AtanValue.lo))) = N3.frac (3249588747472) 1099511627776 := root129_rdn_cert (3249588747472 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (687381669954722899552989347840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3249588747579 : Int)-1) * 687381669954722899552989347840000 < (2031545354817603465945888757543287 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32531297028180448077088620019711 rfl
  have hInt84 : (2031545354817603465945888757543287 : Int) * 1099511627776 ≤ (3249588747579 : Int) * 687381669954722899552989347840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 654850372926542451475900727820288 rfl
  have hBridge85 : (rup ((q11EdgeS000G021082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082F02AtanValue.hi))) = N3.frac (3249588747579) 1099511627776 := root129_rup_cert (3249588747579 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G021082F02.g.lo = N3.frac (203099296717) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3249588747472 : Int) * 68719476736 = (203099296717 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G021082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082F02AtanValue.lo))) = q11EdgeS000G021082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G021082F02.g.hi = N3.frac (3249588747579) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3249588747579 : Int) * 1099511627776 = (3249588747579 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G021082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082F02AtanValue.hi))) = q11EdgeS000G021082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G021082F02.l.lo = N3.frac (437173629277) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (437173629277 : Int) * 274877906944 = (437173629277 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082F02LogValue.lo) = q11EdgeS000G021082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G021082F02.l.hi = N3.frac (3497389034259) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3497389034259 : Int) * 2199023255552 = (3497389034259 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082F02LogValue.hi) = q11EdgeS000G021082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G021082F02.a.lo = N3.frac (1718646788409) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1718646788409 : Int) * 1099511627776 = (1718646788409 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G021082F02AtanValue.lo = q11EdgeS000G021082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G021082F02.a.hi = N3.frac (1718646788411) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1718646788411 : Int) * 1099511627776 = (1718646788411 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G021082F02AtanValue.hi = q11EdgeS000G021082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G021082F02_exact : edge (q11EdgeS000G021082X + frequencyEdge 2) q11EdgeS000G021082Y = q11EdgeS000G021082F02 := by
  rw [q11EdgeS000G021082F02U_exact]
  exact q11EdgeS000G021082F02AtU_exact

end Li2Lean.P0.Q11Data
end
