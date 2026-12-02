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
def q11EdgeS000G021082P04U : Rat := ((517548488887466394691 : Rat) / 312584993459824045000)
def q11EdgeS000G021082P04LogArgument : Rat := ((267995724038032199479029406121841792985481 : Rat) / 97709378136278240986551522360162025000000)
def q11EdgeS000G021082P04AtanArgument : Rat := ((517548488887466394691 : Rat) / 11801935787500000000)
theorem q11EdgeS000G021082P04U_exact : q11EdgeS000G021082X - pinnedEdge 4 = q11EdgeS000G021082P04U := by
  have hBridge1 : q11EdgeS000G021082X = N3.frac (751987233982334428441) (312584993459824045000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751987233982334428441 : Int) * 32 - (24 : Int) * 312584993459824045000) * (312584993459824045000 : Int) = (517548488887466394691 : Int) * 312584993459824045000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G021082X - pinnedEdge 4) = N3.frac (517548488887466394691) (312584993459824045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G021082P04U = N3.frac (517548488887466394691) (312584993459824045000) := rfl
  have hInt9 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (517548488887466394691 : Int) * 312584993459824045000 = (517548488887466394691 : Int) * 312584993459824045000 := rfl
  have hBridge12 : (q11EdgeS000G021082X - pinnedEdge 4) = q11EdgeS000G021082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G021082P04LogArgument_exact : q11EdgeS000G021082P04U ^ 2 + q11EdgeS000G021082Y ^ 2 = q11EdgeS000G021082P04LogArgument := by
  have hBridge1 : q11EdgeS000G021082P04U = N3.frac (517548488887466394691) (312584993459824045000) := rfl
  have hInt2 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97709378136278240986551522360162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (517548488887466394691 : Int) * (517548488887466394691 : Int) * (97709378136278240986551522360162025000000 : Int) = (267856438349699926233873156121841792985481 : Int) * 312584993459824045000 * 312584993459824045000 := rfl
  have hBridge6 : (q11EdgeS000G021082P04U * q11EdgeS000G021082P04U) = N3.frac (267856438349699926233873156121841792985481) (97709378136278240986551522360162025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P04U ^ 2) = (q11EdgeS000G021082P04U * q11EdgeS000G021082P04U) := pow_two q11EdgeS000G021082P04U
  have hBridge8 : (q11EdgeS000G021082P04U ^ 2) = N3.frac (267856438349699926233873156121841792985481) (97709378136278240986551522360162025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((267856438349699926233873156121841792985481 : Int) * 3908375125451129639462060894406481 + (5571427533290929806250000000000 : Int) * 97709378136278240986551522360162025000000) * (97709378136278240986551522360162025000000 : Int) = (267995724038032199479029406121841792985481 : Int) * 97709378136278240986551522360162025000000 * 3908375125451129639462060894406481 := rfl
  have hBridge21 : ((q11EdgeS000G021082P04U ^ 2) + (q11EdgeS000G021082Y ^ 2)) = N3.frac (267995724038032199479029406121841792985481) (97709378136278240986551522360162025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G021082P04LogArgument = N3.frac (267995724038032199479029406121841792985481) (97709378136278240986551522360162025000000) := rfl
  have hInt23 : (97709378136278240986551522360162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97709378136278240986551522360162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (267995724038032199479029406121841792985481 : Int) * 97709378136278240986551522360162025000000 = (267995724038032199479029406121841792985481 : Int) * 97709378136278240986551522360162025000000 := rfl
  have hBridge26 : ((q11EdgeS000G021082P04U ^ 2) + (q11EdgeS000G021082Y ^ 2)) = q11EdgeS000G021082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G021082P04AtanArgument_exact : q11EdgeS000G021082P04U / q11EdgeS000G021082Y = q11EdgeS000G021082P04AtanArgument := by
  have hBridge1 : q11EdgeS000G021082P04U = N3.frac (517548488887466394691) (312584993459824045000) := rfl
  have hBridge2 : q11EdgeS000G021082Y = N3.frac (2360387157500000) (62516998691964809) := rfl
  have hInt3 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62516998691964809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11801935787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2360387157500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (517548488887466394691 : Int) * 62516998691964809 * (11801935787500000000 : Int) = (517548488887466394691 : Int) * 312584993459824045000 * (2360387157500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G021082P04U / q11EdgeS000G021082Y) = N3.frac (517548488887466394691) (11801935787500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G021082P04AtanArgument = N3.frac (517548488887466394691) (11801935787500000000) := rfl
  have hInt10 : (11801935787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (11801935787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (517548488887466394691 : Int) * 11801935787500000000 = (517548488887466394691 : Int) * 11801935787500000000 := rfl
  have hBridge13 : (q11EdgeS000G021082P04U / q11EdgeS000G021082Y) = q11EdgeS000G021082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G021082P04LogK : Int := 2
def q11EdgeS000G021082P04LogDown : Rat := ((376965369643 : Rat) / 549755813888)
def q11EdgeS000G021082P04LogUp : Rat := ((753930739287 : Rat) / 1099511627776)
def q11EdgeS000G021082P04LogY : Rat := ((-172790444245 : Rat) / 926721183531)
theorem q11EdgeS000G021082P04LogK_exact : logRed q11EdgeS000G021082P04LogArgument = q11EdgeS000G021082P04LogK := by
  have hBridge1 : q11EdgeS000G021082P04LogArgument = N3.frac (267995724038032199479029406121841792985481) (97709378136278240986551522360162025000000) := rfl
  have hInt2 : (97709378136278240986551522360162025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-22140249374971514293970157941706308387079 : Int) * 267995724038032199479029406121841792985481 + (60725922882780595334287529364701528120287 : Int) * 97709378136278240986551522360162025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G021082P04LogArgument.num = (267995724038032199479029406121841792985481 : Int) ∧ q11EdgeS000G021082P04LogArgument.den = (97709378136278240986551522360162025000000 : Nat) := N3.canonical hInt2 (-22140249374971514293970157941706308387079) (60725922882780595334287529364701528120287) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 267995724038032199479029406121841792985481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (267995724038032199479029406121841792985481 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 267995724038032199479029406121841792985481 = 137 := N3.log2 hInt5 hInt6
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
  have hInt21 : (267995724038032199479029406121841792985481 : Int) * 1 * (195418756272556481973103044720324050000000 : Int) = (267995724038032199479029406121841792985481 : Int) * 97709378136278240986551522360162025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G021082P04LogArgument / pow2z (1 : Int)) = N3.frac (267995724038032199479029406121841792985481) (195418756272556481973103044720324050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (195418756272556481973103044720324050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195418756272556481973103044720324049999999 rfl
  have hInt41 : (4 : Int) * 195418756272556481973103044720324050000000 < (267995724038032199479029406121841792985481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22312147023870670544676039484229178956442 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G021082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G021082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G021082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 267995724038032199479029406121841792985481 : Int) - (Nat.log2 97709378136278240986551522360162025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G021082P04LogArgument (1) he hBridge42
theorem q11EdgeS000G021082P04LogDown_exact : rdn (q11EdgeS000G021082P04LogArgument / pow2z q11EdgeS000G021082P04LogK) = q11EdgeS000G021082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G021082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G021082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G021082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P04LogArgument = N3.frac (267995724038032199479029406121841792985481) (97709378136278240986551522360162025000000) := rfl
  have hInt10 : (97709378136278240986551522360162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (390837512545112963946206089440648100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (267995724038032199479029406121841792985481 : Int) * 1 * (390837512545112963946206089440648100000000 : Int) = (267995724038032199479029406121841792985481 : Int) * 97709378136278240986551522360162025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082P04LogArgument / pow2z q11EdgeS000G021082P04LogK) = N3.frac (267995724038032199479029406121841792985481) (390837512545112963946206089440648100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (390837512545112963946206089440648100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (753930739286 : Int) * 390837512545112963946206089440648100000000 ≤ (267995724038032199479029406121841792985481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 226159046743340554693988940641376444320256 rfl
  have hInt18 : (267995724038032199479029406121841792985481 : Int) * 1099511627776 < ((753930739286 : Int)+1) * 390837512545112963946206089440648100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 164678465801772409252217148799271655679743 rfl
  have hBridge19 : (rdn (q11EdgeS000G021082P04LogArgument / pow2z q11EdgeS000G021082P04LogK)) = N3.frac (753930739286) 1099511627776 := root129_rdn_cert (753930739286 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G021082P04LogDown = N3.frac (376965369643) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (753930739286 : Int) * 549755813888 = (376965369643 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G021082P04LogArgument / pow2z q11EdgeS000G021082P04LogK)) = q11EdgeS000G021082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G021082P04LogUp_exact : rup (q11EdgeS000G021082P04LogArgument / pow2z q11EdgeS000G021082P04LogK) = q11EdgeS000G021082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G021082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G021082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G021082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P04LogArgument = N3.frac (267995724038032199479029406121841792985481) (97709378136278240986551522360162025000000) := rfl
  have hInt10 : (97709378136278240986551522360162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (390837512545112963946206089440648100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (267995724038032199479029406121841792985481 : Int) * 1 * (390837512545112963946206089440648100000000 : Int) = (267995724038032199479029406121841792985481 : Int) * 97709378136278240986551522360162025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082P04LogArgument / pow2z q11EdgeS000G021082P04LogK) = N3.frac (267995724038032199479029406121841792985481) (390837512545112963946206089440648100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (390837512545112963946206089440648100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((753930739287 : Int)-1) * 390837512545112963946206089440648100000000 < (267995724038032199479029406121841792985481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 226159046743340554693988940641376444320255 rfl
  have hInt18 : (267995724038032199479029406121841792985481 : Int) * 1099511627776 ≤ (753930739287 : Int) * 390837512545112963946206089440648100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 164678465801772409252217148799271655679744 rfl
  have hBridge19 : (rup (q11EdgeS000G021082P04LogArgument / pow2z q11EdgeS000G021082P04LogK)) = N3.frac (753930739287) 1099511627776 := root129_rup_cert (753930739287 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G021082P04LogUp = N3.frac (753930739287) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (753930739287 : Int) * 1099511627776 = (753930739287 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G021082P04LogArgument / pow2z q11EdgeS000G021082P04LogK)) = q11EdgeS000G021082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G021082P04LogY_exact : logCoordinate q11EdgeS000G021082P04LogDown = q11EdgeS000G021082P04LogY := by
  have hBridge1 : q11EdgeS000G021082P04LogDown = N3.frac (376965369643) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((376965369643 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-172790444245 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G021082P04LogDown - (1 : Rat)) = N3.frac (-172790444245) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((376965369643 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (926721183531 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G021082P04LogDown + (1 : Rat)) = N3.frac (926721183531) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (926721183531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (926721183531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-172790444245 : Int) * 549755813888 * (926721183531 : Int) = (-172790444245 : Int) * 549755813888 * (926721183531 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G021082P04LogDown - (1 : Rat)) / (q11EdgeS000G021082P04LogDown + (1 : Rat))) = N3.frac (-172790444245) (926721183531) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G021082P04LogDown = ((q11EdgeS000G021082P04LogDown - (1 : Rat)) / (q11EdgeS000G021082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G021082P04LogDown = N3.frac (-172790444245) (926721183531) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G021082P04LogY = N3.frac (-172790444245) (926721183531) := rfl
  have hInt23 : (926721183531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (926721183531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-172790444245 : Int) * 926721183531 = (-172790444245 : Int) * 926721183531 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G021082P04LogDown = q11EdgeS000G021082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G021082P04LogH0 : Rat := ((12133066748897887602841546018172756177365325980424604587166037978868320766030402838977101576582647863714954735401509572884 : Rat) / 11991137289503010059189401156251188920864684770837374146983548101453723173354099061903414947041310879369356181884040905559)
def q11EdgeS000G021082P04LogH1 : Rat := ((4753714619891766660188448604007563626466032157938579915811255008903262304521899202947071766320293 : Rat) / 13962468115416044991975166764436973821746094145242609951799449589744365131043401697725919002626319)
def q11EdgeS000G021082P04LogH2 : Rat := ((16672827686675436077688729310094666351382720478966818643014750963516963104 : Rat) / 81289418662843817614586512110736264346224021084658007182182310327204767395)
def q11EdgeS000G021082P04LogH3 : Rat := ((2779585224212837540143513661575413412562227138477 : Rat) / 18930663352411746767664450538545859679529828783039)
def q11EdgeS000G021082P04LogH4 : Rat := ((359838611505834493499548 : Rat) / 3148977890685357080635857)
def q11EdgeS000G021082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G021082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G021082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G021082P04LogP1 : Rat := ((29856537622384453620025 : Rat) / 858812152005097385627961)
def q11EdgeS000G021082P04LogP2 : Rat := ((891412838796858322824528814747050327081000625 : Rat) / 737558312431626497441472098904384143358305017521)
def q11EdgeS000G021082P04LogP3 : Rat := ((26614500958614928623626579809725316689715726704655164731680537515625 : Rat) / 633424041528653124269505289174568293606940424036296159861160859692504681)
def q11EdgeS000G021082P04LogP4 : Rat := ((794616849171873722700850000187609748584020568544857769167805745720847515793469851250390625 : Rat) / 543992264236988765921110393419622356691406265399062725394783750249780459651041624586724116985441)
def q11EdgeS000G021082P04LogP5 : Rat := ((23724507852680640670248109758084592319569419829776482605243713094257558115641346276337859282077504698476572265625 : Rat) / 467187167123493898409976668425370996916805900162495096635722653303391811948861002411821361573038086209195695398079515801)
def q11EdgeS000G021082P04LogP6 : Rat := ((708331661276114954649600596772551077359165778515869163857134082501872204583957094015486037188791573350901290218182854153923047119140625 : Rat) / 401226016386492877803604552479566208119916258505032732869447081898740897414554574392575664236108629961972612133799196285974291382524691206911761)
theorem q11EdgeS000G021082P04LogH6_exact : hsum (q11EdgeS000G021082P04LogY ^ 2) 6 0 = q11EdgeS000G021082P04LogH6 := by
  have hBridge1 : q11EdgeS000G021082P04LogY = N3.frac (-172790444245) (926721183531) := rfl
  have hInt2 : (926721183531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926721183531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858812152005097385627961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172790444245 : Int) * (-172790444245 : Int) * (858812152005097385627961 : Int) = (29856537622384453620025 : Int) * 926721183531 * 926721183531 := rfl
  have hBridge6 : (q11EdgeS000G021082P04LogY * q11EdgeS000G021082P04LogY) = N3.frac (29856537622384453620025) (858812152005097385627961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P04LogY ^ 2) = (q11EdgeS000G021082P04LogY * q11EdgeS000G021082P04LogY) := pow_two q11EdgeS000G021082P04LogY
  have hBridge8 : (q11EdgeS000G021082P04LogY ^ 2) = N3.frac (29856537622384453620025) (858812152005097385627961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G021082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G021082P04LogH5_exact : hsum (q11EdgeS000G021082P04LogY ^ 2) 5 1 = q11EdgeS000G021082P04LogH5 := by
  have hBridge1 : q11EdgeS000G021082P04LogY = N3.frac (-172790444245) (926721183531) := rfl
  have hInt2 : (926721183531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926721183531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858812152005097385627961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172790444245 : Int) * (-172790444245 : Int) * (858812152005097385627961 : Int) = (29856537622384453620025 : Int) * 926721183531 * 926721183531 := rfl
  have hBridge6 : (q11EdgeS000G021082P04LogY * q11EdgeS000G021082P04LogY) = N3.frac (29856537622384453620025) (858812152005097385627961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P04LogY ^ 2) = (q11EdgeS000G021082P04LogY * q11EdgeS000G021082P04LogY) := pow_two q11EdgeS000G021082P04LogY
  have hBridge8 : (q11EdgeS000G021082P04LogY ^ 2) = N3.frac (29856537622384453620025) (858812152005097385627961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (858812152005097385627961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29856537622384453620025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 858812152005097385627961 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G021082P04LogY ^ 2) * q11EdgeS000G021082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G021082P04LogY ^ 2) * q11EdgeS000G021082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G021082P04LogY ^ 2) * q11EdgeS000G021082P04LogH6)) = q11EdgeS000G021082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082P04LogY ^ 2) 5 0 q11EdgeS000G021082P04LogH6 q11EdgeS000G021082P04LogH5 q11EdgeS000G021082P04LogH6_exact hBridge32
theorem q11EdgeS000G021082P04LogH4_exact : hsum (q11EdgeS000G021082P04LogY ^ 2) 4 2 = q11EdgeS000G021082P04LogH4 := by
  have hBridge1 : q11EdgeS000G021082P04LogY = N3.frac (-172790444245) (926721183531) := rfl
  have hInt2 : (926721183531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926721183531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858812152005097385627961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172790444245 : Int) * (-172790444245 : Int) * (858812152005097385627961 : Int) = (29856537622384453620025 : Int) * 926721183531 * 926721183531 := rfl
  have hBridge6 : (q11EdgeS000G021082P04LogY * q11EdgeS000G021082P04LogY) = N3.frac (29856537622384453620025) (858812152005097385627961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P04LogY ^ 2) = (q11EdgeS000G021082P04LogY * q11EdgeS000G021082P04LogY) := pow_two q11EdgeS000G021082P04LogY
  have hBridge8 : (q11EdgeS000G021082P04LogY ^ 2) = N3.frac (29856537622384453620025) (858812152005097385627961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P04LogH4 = N3.frac (359838611505834493499548) (3148977890685357080635857) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (858812152005097385627961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9446933672056071241907571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29856537622384453620025 : Int) * (1 : Int) * (9446933672056071241907571 : Int) = (29856537622384453620025 : Int) * 858812152005097385627961 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G021082P04LogY ^ 2) * q11EdgeS000G021082P04LogH5) = N3.frac (29856537622384453620025) (9446933672056071241907571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9446933672056071241907571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3148977890685357080635857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9446933672056071241907571 + (29856537622384453620025 : Int) * 9) * (3148977890685357080635857 : Int) = (359838611505834493499548 : Int) * 9 * 9446933672056071241907571 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G021082P04LogY ^ 2) * q11EdgeS000G021082P04LogH5)) = N3.frac (359838611505834493499548) (3148977890685357080635857) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3148977890685357080635857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3148977890685357080635857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (359838611505834493499548 : Int) * 3148977890685357080635857 = (359838611505834493499548 : Int) * 3148977890685357080635857 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G021082P04LogY ^ 2) * q11EdgeS000G021082P04LogH5)) = q11EdgeS000G021082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082P04LogY ^ 2) 4 1 q11EdgeS000G021082P04LogH5 q11EdgeS000G021082P04LogH4 q11EdgeS000G021082P04LogH5_exact hBridge32
theorem q11EdgeS000G021082P04LogH3_exact : hsum (q11EdgeS000G021082P04LogY ^ 2) 3 3 = q11EdgeS000G021082P04LogH3 := by
  have hBridge1 : q11EdgeS000G021082P04LogY = N3.frac (-172790444245) (926721183531) := rfl
  have hInt2 : (926721183531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926721183531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858812152005097385627961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172790444245 : Int) * (-172790444245 : Int) * (858812152005097385627961 : Int) = (29856537622384453620025 : Int) * 926721183531 * 926721183531 := rfl
  have hBridge6 : (q11EdgeS000G021082P04LogY * q11EdgeS000G021082P04LogY) = N3.frac (29856537622384453620025) (858812152005097385627961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P04LogY ^ 2) = (q11EdgeS000G021082P04LogY * q11EdgeS000G021082P04LogY) := pow_two q11EdgeS000G021082P04LogY
  have hBridge8 : (q11EdgeS000G021082P04LogY ^ 2) = N3.frac (29856537622384453620025) (858812152005097385627961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P04LogH3 = N3.frac (2779585224212837540143513661575413412562227138477) (18930663352411746767664450538545859679529828783039) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082P04LogH4 = N3.frac (359838611505834493499548) (3148977890685357080635857) := rfl
  have hInt19 : (858812152005097385627961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3148977890685357080635857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2704380478915963823952064362649408525647118397577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29856537622384453620025 : Int) * (359838611505834493499548 : Int) * (2704380478915963823952064362649408525647118397577 : Int) = (10743535042410530884492756989429269559301248700 : Int) * 858812152005097385627961 * 3148977890685357080635857 := rfl
  have hBridge23 : ((q11EdgeS000G021082P04LogY ^ 2) * q11EdgeS000G021082P04LogH4) = N3.frac (10743535042410530884492756989429269559301248700) (2704380478915963823952064362649408525647118397577) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2704380478915963823952064362649408525647118397577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18930663352411746767664450538545859679529828783039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2704380478915963823952064362649408525647118397577 + (10743535042410530884492756989429269559301248700 : Int) * 7) * (18930663352411746767664450538545859679529828783039 : Int) = (2779585224212837540143513661575413412562227138477 : Int) * 7 * 2704380478915963823952064362649408525647118397577 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G021082P04LogY ^ 2) * q11EdgeS000G021082P04LogH4)) = N3.frac (2779585224212837540143513661575413412562227138477) (18930663352411746767664450538545859679529828783039) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18930663352411746767664450538545859679529828783039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18930663352411746767664450538545859679529828783039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2779585224212837540143513661575413412562227138477 : Int) * 18930663352411746767664450538545859679529828783039 = (2779585224212837540143513661575413412562227138477 : Int) * 18930663352411746767664450538545859679529828783039 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G021082P04LogY ^ 2) * q11EdgeS000G021082P04LogH4)) = q11EdgeS000G021082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082P04LogY ^ 2) 3 2 q11EdgeS000G021082P04LogH4 q11EdgeS000G021082P04LogH3 q11EdgeS000G021082P04LogH4_exact hBridge32
theorem q11EdgeS000G021082P04LogH2_exact : hsum (q11EdgeS000G021082P04LogY ^ 2) 2 4 = q11EdgeS000G021082P04LogH2 := by
  have hBridge1 : q11EdgeS000G021082P04LogY = N3.frac (-172790444245) (926721183531) := rfl
  have hInt2 : (926721183531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926721183531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858812152005097385627961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172790444245 : Int) * (-172790444245 : Int) * (858812152005097385627961 : Int) = (29856537622384453620025 : Int) * 926721183531 * 926721183531 := rfl
  have hBridge6 : (q11EdgeS000G021082P04LogY * q11EdgeS000G021082P04LogY) = N3.frac (29856537622384453620025) (858812152005097385627961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P04LogY ^ 2) = (q11EdgeS000G021082P04LogY * q11EdgeS000G021082P04LogY) := pow_two q11EdgeS000G021082P04LogY
  have hBridge8 : (q11EdgeS000G021082P04LogY ^ 2) = N3.frac (29856537622384453620025) (858812152005097385627961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P04LogH2 = N3.frac (16672827686675436077688729310094666351382720478966818643014750963516963104) (81289418662843817614586512110736264346224021084658007182182310327204767395) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082P04LogH3 = N3.frac (2779585224212837540143513661575413412562227138477) (18930663352411746767664450538545859679529828783039) := rfl
  have hInt19 : (858812152005097385627961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18930663352411746767664450538545859679529828783039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16257883732568763522917302422147252869244804216931601436436462065440953479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29856537622384453620025 : Int) * (2779585224212837540143513661575413412562227138477 : Int) * (16257883732568763522917302422147252869244804216931601436436462065440953479 : Int) = (82988790821334510954285377589482696427583252407043441315657779615201925 : Int) * 858812152005097385627961 * 18930663352411746767664450538545859679529828783039 := rfl
  have hBridge23 : ((q11EdgeS000G021082P04LogY ^ 2) * q11EdgeS000G021082P04LogH3) = N3.frac (82988790821334510954285377589482696427583252407043441315657779615201925) (16257883732568763522917302422147252869244804216931601436436462065440953479) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16257883732568763522917302422147252869244804216931601436436462065440953479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (81289418662843817614586512110736264346224021084658007182182310327204767395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16257883732568763522917302422147252869244804216931601436436462065440953479 + (82988790821334510954285377589482696427583252407043441315657779615201925 : Int) * 5) * (81289418662843817614586512110736264346224021084658007182182310327204767395 : Int) = (16672827686675436077688729310094666351382720478966818643014750963516963104 : Int) * 5 * 16257883732568763522917302422147252869244804216931601436436462065440953479 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G021082P04LogY ^ 2) * q11EdgeS000G021082P04LogH3)) = N3.frac (16672827686675436077688729310094666351382720478966818643014750963516963104) (81289418662843817614586512110736264346224021084658007182182310327204767395) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (81289418662843817614586512110736264346224021084658007182182310327204767395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (81289418662843817614586512110736264346224021084658007182182310327204767395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16672827686675436077688729310094666351382720478966818643014750963516963104 : Int) * 81289418662843817614586512110736264346224021084658007182182310327204767395 = (16672827686675436077688729310094666351382720478966818643014750963516963104 : Int) * 81289418662843817614586512110736264346224021084658007182182310327204767395 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G021082P04LogY ^ 2) * q11EdgeS000G021082P04LogH3)) = q11EdgeS000G021082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082P04LogY ^ 2) 2 3 q11EdgeS000G021082P04LogH3 q11EdgeS000G021082P04LogH2 q11EdgeS000G021082P04LogH3_exact hBridge32
theorem q11EdgeS000G021082P04LogH1_exact : hsum (q11EdgeS000G021082P04LogY ^ 2) 1 5 = q11EdgeS000G021082P04LogH1 := by
  have hBridge1 : q11EdgeS000G021082P04LogY = N3.frac (-172790444245) (926721183531) := rfl
  have hInt2 : (926721183531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926721183531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858812152005097385627961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172790444245 : Int) * (-172790444245 : Int) * (858812152005097385627961 : Int) = (29856537622384453620025 : Int) * 926721183531 * 926721183531 := rfl
  have hBridge6 : (q11EdgeS000G021082P04LogY * q11EdgeS000G021082P04LogY) = N3.frac (29856537622384453620025) (858812152005097385627961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P04LogY ^ 2) = (q11EdgeS000G021082P04LogY * q11EdgeS000G021082P04LogY) := pow_two q11EdgeS000G021082P04LogY
  have hBridge8 : (q11EdgeS000G021082P04LogY ^ 2) = N3.frac (29856537622384453620025) (858812152005097385627961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P04LogH1 = N3.frac (4753714619891766660188448604007563626466032157938579915811255008903262304521899202947071766320293) (13962468115416044991975166764436973821746094145242609951799449589744365131043401697725919002626319) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082P04LogH2 = N3.frac (16672827686675436077688729310094666351382720478966818643014750963516963104) (81289418662843817614586512110736264346224021084658007182182310327204767395) := rfl
  have hInt19 : (858812152005097385627961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (81289418662843817614586512110736264346224021084658007182182310327204767395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13962468115416044991975166764436973821746094145242609951799449589744365131043401697725919002626319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29856537622384453620025 : Int) * (16672827686675436077688729310094666351382720478966818643014750963516963104 : Int) * (13962468115416044991975166764436973821746094145242609951799449589744365131043401697725919002626319 : Int) = (99558581419751662863393015861905685884000776191043265211438478988473927507431970371765432111520 : Int) * 858812152005097385627961 * 81289418662843817614586512110736264346224021084658007182182310327204767395 := rfl
  have hBridge23 : ((q11EdgeS000G021082P04LogY ^ 2) * q11EdgeS000G021082P04LogH2) = N3.frac (99558581419751662863393015861905685884000776191043265211438478988473927507431970371765432111520) (13962468115416044991975166764436973821746094145242609951799449589744365131043401697725919002626319) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13962468115416044991975166764436973821746094145242609951799449589744365131043401697725919002626319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13962468115416044991975166764436973821746094145242609951799449589744365131043401697725919002626319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13962468115416044991975166764436973821746094145242609951799449589744365131043401697725919002626319 + (99558581419751662863393015861905685884000776191043265211438478988473927507431970371765432111520 : Int) * 3) * (13962468115416044991975166764436973821746094145242609951799449589744365131043401697725919002626319 : Int) = (4753714619891766660188448604007563626466032157938579915811255008903262304521899202947071766320293 : Int) * 3 * 13962468115416044991975166764436973821746094145242609951799449589744365131043401697725919002626319 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G021082P04LogY ^ 2) * q11EdgeS000G021082P04LogH2)) = N3.frac (4753714619891766660188448604007563626466032157938579915811255008903262304521899202947071766320293) (13962468115416044991975166764436973821746094145242609951799449589744365131043401697725919002626319) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13962468115416044991975166764436973821746094145242609951799449589744365131043401697725919002626319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13962468115416044991975166764436973821746094145242609951799449589744365131043401697725919002626319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4753714619891766660188448604007563626466032157938579915811255008903262304521899202947071766320293 : Int) * 13962468115416044991975166764436973821746094145242609951799449589744365131043401697725919002626319 = (4753714619891766660188448604007563626466032157938579915811255008903262304521899202947071766320293 : Int) * 13962468115416044991975166764436973821746094145242609951799449589744365131043401697725919002626319 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G021082P04LogY ^ 2) * q11EdgeS000G021082P04LogH2)) = q11EdgeS000G021082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082P04LogY ^ 2) 1 4 q11EdgeS000G021082P04LogH2 q11EdgeS000G021082P04LogH1 q11EdgeS000G021082P04LogH2_exact hBridge32
theorem q11EdgeS000G021082P04LogH0_exact : hsum (q11EdgeS000G021082P04LogY ^ 2) 0 6 = q11EdgeS000G021082P04LogH0 := by
  have hBridge1 : q11EdgeS000G021082P04LogY = N3.frac (-172790444245) (926721183531) := rfl
  have hInt2 : (926721183531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926721183531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858812152005097385627961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172790444245 : Int) * (-172790444245 : Int) * (858812152005097385627961 : Int) = (29856537622384453620025 : Int) * 926721183531 * 926721183531 := rfl
  have hBridge6 : (q11EdgeS000G021082P04LogY * q11EdgeS000G021082P04LogY) = N3.frac (29856537622384453620025) (858812152005097385627961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P04LogY ^ 2) = (q11EdgeS000G021082P04LogY * q11EdgeS000G021082P04LogY) := pow_two q11EdgeS000G021082P04LogY
  have hBridge8 : (q11EdgeS000G021082P04LogY ^ 2) = N3.frac (29856537622384453620025) (858812152005097385627961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P04LogH0 = N3.frac (12133066748897887602841546018172756177365325980424604587166037978868320766030402838977101576582647863714954735401509572884) (11991137289503010059189401156251188920864684770837374146983548101453723173354099061903414947041310879369356181884040905559) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082P04LogH1 = N3.frac (4753714619891766660188448604007563626466032157938579915811255008903262304521899202947071766320293) (13962468115416044991975166764436973821746094145242609951799449589744365131043401697725919002626319) := rfl
  have hInt19 : (858812152005097385627961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13962468115416044991975166764436973821746094145242609951799449589744365131043401697725919002626319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11991137289503010059189401156251188920864684770837374146983548101453723173354099061903414947041310879369356181884040905559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29856537622384453620025 : Int) * (4753714619891766660188448604007563626466032157938579915811255008903262304521899202947071766320293 : Int) * (11991137289503010059189401156251188920864684770837374146983548101453723173354099061903414947041310879369356181884040905559 : Int) = (141929459394877543652144861921567256500641209587230440182489877414597592676303777073686629541336984345598553517468667325 : Int) * 858812152005097385627961 * 13962468115416044991975166764436973821746094145242609951799449589744365131043401697725919002626319 := rfl
  have hBridge23 : ((q11EdgeS000G021082P04LogY ^ 2) * q11EdgeS000G021082P04LogH1) = N3.frac (141929459394877543652144861921567256500641209587230440182489877414597592676303777073686629541336984345598553517468667325) (11991137289503010059189401156251188920864684770837374146983548101453723173354099061903414947041310879369356181884040905559) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11991137289503010059189401156251188920864684770837374146983548101453723173354099061903414947041310879369356181884040905559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11991137289503010059189401156251188920864684770837374146983548101453723173354099061903414947041310879369356181884040905559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11991137289503010059189401156251188920864684770837374146983548101453723173354099061903414947041310879369356181884040905559 + (141929459394877543652144861921567256500641209587230440182489877414597592676303777073686629541336984345598553517468667325 : Int) * 1) * (11991137289503010059189401156251188920864684770837374146983548101453723173354099061903414947041310879369356181884040905559 : Int) = (12133066748897887602841546018172756177365325980424604587166037978868320766030402838977101576582647863714954735401509572884 : Int) * 1 * 11991137289503010059189401156251188920864684770837374146983548101453723173354099061903414947041310879369356181884040905559 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G021082P04LogY ^ 2) * q11EdgeS000G021082P04LogH1)) = N3.frac (12133066748897887602841546018172756177365325980424604587166037978868320766030402838977101576582647863714954735401509572884) (11991137289503010059189401156251188920864684770837374146983548101453723173354099061903414947041310879369356181884040905559) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11991137289503010059189401156251188920864684770837374146983548101453723173354099061903414947041310879369356181884040905559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11991137289503010059189401156251188920864684770837374146983548101453723173354099061903414947041310879369356181884040905559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12133066748897887602841546018172756177365325980424604587166037978868320766030402838977101576582647863714954735401509572884 : Int) * 11991137289503010059189401156251188920864684770837374146983548101453723173354099061903414947041310879369356181884040905559 = (12133066748897887602841546018172756177365325980424604587166037978868320766030402838977101576582647863714954735401509572884 : Int) * 11991137289503010059189401156251188920864684770837374146983548101453723173354099061903414947041310879369356181884040905559 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G021082P04LogY ^ 2) * q11EdgeS000G021082P04LogH1)) = q11EdgeS000G021082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082P04LogY ^ 2) 0 5 q11EdgeS000G021082P04LogH1 q11EdgeS000G021082P04LogH0 q11EdgeS000G021082P04LogH1_exact hBridge32
theorem q11EdgeS000G021082P04LogP0_exact : (q11EdgeS000G021082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G021082P04LogP0 := by
  have hBridge1 : q11EdgeS000G021082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G021082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G021082P04LogP1_exact : (q11EdgeS000G021082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G021082P04LogP1 := by
  have hBridge1 : q11EdgeS000G021082P04LogP1 = N3.frac (29856537622384453620025) (858812152005097385627961) := rfl
  have hBridge2 : q11EdgeS000G021082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G021082P04LogY = N3.frac (-172790444245) (926721183531) := rfl
  have hInt4 : (926721183531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926721183531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (858812152005097385627961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-172790444245 : Int) * (-172790444245 : Int) * (858812152005097385627961 : Int) = (29856537622384453620025 : Int) * 926721183531 * 926721183531 := rfl
  have hBridge8 : (q11EdgeS000G021082P04LogY * q11EdgeS000G021082P04LogY) = N3.frac (29856537622384453620025) (858812152005097385627961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P04LogY ^ 2) = (q11EdgeS000G021082P04LogY * q11EdgeS000G021082P04LogY) := pow_two q11EdgeS000G021082P04LogY
  have hBridge10 : (q11EdgeS000G021082P04LogY ^ 2) = N3.frac (29856537622384453620025) (858812152005097385627961) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (858812152005097385627961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (858812152005097385627961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (29856537622384453620025 : Int) * (858812152005097385627961 : Int) = (29856537622384453620025 : Int) * 1 * 858812152005097385627961 := rfl
  have hBridge15 : (q11EdgeS000G021082P04LogP0 * (q11EdgeS000G021082P04LogY ^ 2)) = N3.frac (29856537622384453620025) (858812152005097385627961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (858812152005097385627961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (858812152005097385627961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29856537622384453620025 : Int) * 858812152005097385627961 = (29856537622384453620025 : Int) * 858812152005097385627961 := rfl
  have hBridge19 : (q11EdgeS000G021082P04LogP0 * (q11EdgeS000G021082P04LogY ^ 2)) = q11EdgeS000G021082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P04LogY ^ 2) 0 q11EdgeS000G021082P04LogP0 q11EdgeS000G021082P04LogP1 q11EdgeS000G021082P04LogP0_exact hBridge19
theorem q11EdgeS000G021082P04LogP2_exact : (q11EdgeS000G021082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G021082P04LogP2 := by
  have hBridge1 : q11EdgeS000G021082P04LogP2 = N3.frac (891412838796858322824528814747050327081000625) (737558312431626497441472098904384143358305017521) := rfl
  have hBridge2 : q11EdgeS000G021082P04LogP1 = N3.frac (29856537622384453620025) (858812152005097385627961) := rfl
  have hBridge3 : q11EdgeS000G021082P04LogY = N3.frac (-172790444245) (926721183531) := rfl
  have hInt4 : (926721183531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926721183531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (858812152005097385627961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-172790444245 : Int) * (-172790444245 : Int) * (858812152005097385627961 : Int) = (29856537622384453620025 : Int) * 926721183531 * 926721183531 := rfl
  have hBridge8 : (q11EdgeS000G021082P04LogY * q11EdgeS000G021082P04LogY) = N3.frac (29856537622384453620025) (858812152005097385627961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P04LogY ^ 2) = (q11EdgeS000G021082P04LogY * q11EdgeS000G021082P04LogY) := pow_two q11EdgeS000G021082P04LogY
  have hBridge10 : (q11EdgeS000G021082P04LogY ^ 2) = N3.frac (29856537622384453620025) (858812152005097385627961) := hBridge9.trans hBridge8
  have hInt11 : (858812152005097385627961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (858812152005097385627961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (737558312431626497441472098904384143358305017521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29856537622384453620025 : Int) * (29856537622384453620025 : Int) * (737558312431626497441472098904384143358305017521 : Int) = (891412838796858322824528814747050327081000625 : Int) * 858812152005097385627961 * 858812152005097385627961 := rfl
  have hBridge15 : (q11EdgeS000G021082P04LogP1 * (q11EdgeS000G021082P04LogY ^ 2)) = N3.frac (891412838796858322824528814747050327081000625) (737558312431626497441472098904384143358305017521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (737558312431626497441472098904384143358305017521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (737558312431626497441472098904384143358305017521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (891412838796858322824528814747050327081000625 : Int) * 737558312431626497441472098904384143358305017521 = (891412838796858322824528814747050327081000625 : Int) * 737558312431626497441472098904384143358305017521 := rfl
  have hBridge19 : (q11EdgeS000G021082P04LogP1 * (q11EdgeS000G021082P04LogY ^ 2)) = q11EdgeS000G021082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P04LogY ^ 2) 1 q11EdgeS000G021082P04LogP1 q11EdgeS000G021082P04LogP2 q11EdgeS000G021082P04LogP1_exact hBridge19
theorem q11EdgeS000G021082P04LogP3_exact : (q11EdgeS000G021082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G021082P04LogP3 := by
  have hBridge1 : q11EdgeS000G021082P04LogP3 = N3.frac (26614500958614928623626579809725316689715726704655164731680537515625) (633424041528653124269505289174568293606940424036296159861160859692504681) := rfl
  have hBridge2 : q11EdgeS000G021082P04LogP2 = N3.frac (891412838796858322824528814747050327081000625) (737558312431626497441472098904384143358305017521) := rfl
  have hBridge3 : q11EdgeS000G021082P04LogY = N3.frac (-172790444245) (926721183531) := rfl
  have hInt4 : (926721183531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926721183531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (858812152005097385627961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-172790444245 : Int) * (-172790444245 : Int) * (858812152005097385627961 : Int) = (29856537622384453620025 : Int) * 926721183531 * 926721183531 := rfl
  have hBridge8 : (q11EdgeS000G021082P04LogY * q11EdgeS000G021082P04LogY) = N3.frac (29856537622384453620025) (858812152005097385627961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P04LogY ^ 2) = (q11EdgeS000G021082P04LogY * q11EdgeS000G021082P04LogY) := pow_two q11EdgeS000G021082P04LogY
  have hBridge10 : (q11EdgeS000G021082P04LogY ^ 2) = N3.frac (29856537622384453620025) (858812152005097385627961) := hBridge9.trans hBridge8
  have hInt11 : (737558312431626497441472098904384143358305017521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (858812152005097385627961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (633424041528653124269505289174568293606940424036296159861160859692504681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (891412838796858322824528814747050327081000625 : Int) * (29856537622384453620025 : Int) * (633424041528653124269505289174568293606940424036296159861160859692504681 : Int) = (26614500958614928623626579809725316689715726704655164731680537515625 : Int) * 737558312431626497441472098904384143358305017521 * 858812152005097385627961 := rfl
  have hBridge15 : (q11EdgeS000G021082P04LogP2 * (q11EdgeS000G021082P04LogY ^ 2)) = N3.frac (26614500958614928623626579809725316689715726704655164731680537515625) (633424041528653124269505289174568293606940424036296159861160859692504681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (633424041528653124269505289174568293606940424036296159861160859692504681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (633424041528653124269505289174568293606940424036296159861160859692504681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26614500958614928623626579809725316689715726704655164731680537515625 : Int) * 633424041528653124269505289174568293606940424036296159861160859692504681 = (26614500958614928623626579809725316689715726704655164731680537515625 : Int) * 633424041528653124269505289174568293606940424036296159861160859692504681 := rfl
  have hBridge19 : (q11EdgeS000G021082P04LogP2 * (q11EdgeS000G021082P04LogY ^ 2)) = q11EdgeS000G021082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P04LogY ^ 2) 2 q11EdgeS000G021082P04LogP2 q11EdgeS000G021082P04LogP3 q11EdgeS000G021082P04LogP2_exact hBridge19
theorem q11EdgeS000G021082P04LogP4_exact : (q11EdgeS000G021082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G021082P04LogP4 := by
  have hBridge1 : q11EdgeS000G021082P04LogP4 = N3.frac (794616849171873722700850000187609748584020568544857769167805745720847515793469851250390625) (543992264236988765921110393419622356691406265399062725394783750249780459651041624586724116985441) := rfl
  have hBridge2 : q11EdgeS000G021082P04LogP3 = N3.frac (26614500958614928623626579809725316689715726704655164731680537515625) (633424041528653124269505289174568293606940424036296159861160859692504681) := rfl
  have hBridge3 : q11EdgeS000G021082P04LogY = N3.frac (-172790444245) (926721183531) := rfl
  have hInt4 : (926721183531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926721183531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (858812152005097385627961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-172790444245 : Int) * (-172790444245 : Int) * (858812152005097385627961 : Int) = (29856537622384453620025 : Int) * 926721183531 * 926721183531 := rfl
  have hBridge8 : (q11EdgeS000G021082P04LogY * q11EdgeS000G021082P04LogY) = N3.frac (29856537622384453620025) (858812152005097385627961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P04LogY ^ 2) = (q11EdgeS000G021082P04LogY * q11EdgeS000G021082P04LogY) := pow_two q11EdgeS000G021082P04LogY
  have hBridge10 : (q11EdgeS000G021082P04LogY ^ 2) = N3.frac (29856537622384453620025) (858812152005097385627961) := hBridge9.trans hBridge8
  have hInt11 : (633424041528653124269505289174568293606940424036296159861160859692504681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (858812152005097385627961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (543992264236988765921110393419622356691406265399062725394783750249780459651041624586724116985441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26614500958614928623626579809725316689715726704655164731680537515625 : Int) * (29856537622384453620025 : Int) * (543992264236988765921110393419622356691406265399062725394783750249780459651041624586724116985441 : Int) = (794616849171873722700850000187609748584020568544857769167805745720847515793469851250390625 : Int) * 633424041528653124269505289174568293606940424036296159861160859692504681 * 858812152005097385627961 := rfl
  have hBridge15 : (q11EdgeS000G021082P04LogP3 * (q11EdgeS000G021082P04LogY ^ 2)) = N3.frac (794616849171873722700850000187609748584020568544857769167805745720847515793469851250390625) (543992264236988765921110393419622356691406265399062725394783750249780459651041624586724116985441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (543992264236988765921110393419622356691406265399062725394783750249780459651041624586724116985441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (543992264236988765921110393419622356691406265399062725394783750249780459651041624586724116985441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (794616849171873722700850000187609748584020568544857769167805745720847515793469851250390625 : Int) * 543992264236988765921110393419622356691406265399062725394783750249780459651041624586724116985441 = (794616849171873722700850000187609748584020568544857769167805745720847515793469851250390625 : Int) * 543992264236988765921110393419622356691406265399062725394783750249780459651041624586724116985441 := rfl
  have hBridge19 : (q11EdgeS000G021082P04LogP3 * (q11EdgeS000G021082P04LogY ^ 2)) = q11EdgeS000G021082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P04LogY ^ 2) 3 q11EdgeS000G021082P04LogP3 q11EdgeS000G021082P04LogP4 q11EdgeS000G021082P04LogP3_exact hBridge19
theorem q11EdgeS000G021082P04LogP5_exact : (q11EdgeS000G021082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G021082P04LogP5 := by
  have hBridge1 : q11EdgeS000G021082P04LogP5 = N3.frac (23724507852680640670248109758084592319569419829776482605243713094257558115641346276337859282077504698476572265625) (467187167123493898409976668425370996916805900162495096635722653303391811948861002411821361573038086209195695398079515801) := rfl
  have hBridge2 : q11EdgeS000G021082P04LogP4 = N3.frac (794616849171873722700850000187609748584020568544857769167805745720847515793469851250390625) (543992264236988765921110393419622356691406265399062725394783750249780459651041624586724116985441) := rfl
  have hBridge3 : q11EdgeS000G021082P04LogY = N3.frac (-172790444245) (926721183531) := rfl
  have hInt4 : (926721183531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926721183531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (858812152005097385627961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-172790444245 : Int) * (-172790444245 : Int) * (858812152005097385627961 : Int) = (29856537622384453620025 : Int) * 926721183531 * 926721183531 := rfl
  have hBridge8 : (q11EdgeS000G021082P04LogY * q11EdgeS000G021082P04LogY) = N3.frac (29856537622384453620025) (858812152005097385627961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P04LogY ^ 2) = (q11EdgeS000G021082P04LogY * q11EdgeS000G021082P04LogY) := pow_two q11EdgeS000G021082P04LogY
  have hBridge10 : (q11EdgeS000G021082P04LogY ^ 2) = N3.frac (29856537622384453620025) (858812152005097385627961) := hBridge9.trans hBridge8
  have hInt11 : (543992264236988765921110393419622356691406265399062725394783750249780459651041624586724116985441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (858812152005097385627961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (467187167123493898409976668425370996916805900162495096635722653303391811948861002411821361573038086209195695398079515801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (794616849171873722700850000187609748584020568544857769167805745720847515793469851250390625 : Int) * (29856537622384453620025 : Int) * (467187167123493898409976668425370996916805900162495096635722653303391811948861002411821361573038086209195695398079515801 : Int) = (23724507852680640670248109758084592319569419829776482605243713094257558115641346276337859282077504698476572265625 : Int) * 543992264236988765921110393419622356691406265399062725394783750249780459651041624586724116985441 * 858812152005097385627961 := rfl
  have hBridge15 : (q11EdgeS000G021082P04LogP4 * (q11EdgeS000G021082P04LogY ^ 2)) = N3.frac (23724507852680640670248109758084592319569419829776482605243713094257558115641346276337859282077504698476572265625) (467187167123493898409976668425370996916805900162495096635722653303391811948861002411821361573038086209195695398079515801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (467187167123493898409976668425370996916805900162495096635722653303391811948861002411821361573038086209195695398079515801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (467187167123493898409976668425370996916805900162495096635722653303391811948861002411821361573038086209195695398079515801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23724507852680640670248109758084592319569419829776482605243713094257558115641346276337859282077504698476572265625 : Int) * 467187167123493898409976668425370996916805900162495096635722653303391811948861002411821361573038086209195695398079515801 = (23724507852680640670248109758084592319569419829776482605243713094257558115641346276337859282077504698476572265625 : Int) * 467187167123493898409976668425370996916805900162495096635722653303391811948861002411821361573038086209195695398079515801 := rfl
  have hBridge19 : (q11EdgeS000G021082P04LogP4 * (q11EdgeS000G021082P04LogY ^ 2)) = q11EdgeS000G021082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P04LogY ^ 2) 4 q11EdgeS000G021082P04LogP4 q11EdgeS000G021082P04LogP5 q11EdgeS000G021082P04LogP4_exact hBridge19
theorem q11EdgeS000G021082P04LogP6_exact : (q11EdgeS000G021082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G021082P04LogP6 := by
  have hBridge1 : q11EdgeS000G021082P04LogP6 = N3.frac (708331661276114954649600596772551077359165778515869163857134082501872204583957094015486037188791573350901290218182854153923047119140625) (401226016386492877803604552479566208119916258505032732869447081898740897414554574392575664236108629961972612133799196285974291382524691206911761) := rfl
  have hBridge2 : q11EdgeS000G021082P04LogP5 = N3.frac (23724507852680640670248109758084592319569419829776482605243713094257558115641346276337859282077504698476572265625) (467187167123493898409976668425370996916805900162495096635722653303391811948861002411821361573038086209195695398079515801) := rfl
  have hBridge3 : q11EdgeS000G021082P04LogY = N3.frac (-172790444245) (926721183531) := rfl
  have hInt4 : (926721183531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926721183531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (858812152005097385627961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-172790444245 : Int) * (-172790444245 : Int) * (858812152005097385627961 : Int) = (29856537622384453620025 : Int) * 926721183531 * 926721183531 := rfl
  have hBridge8 : (q11EdgeS000G021082P04LogY * q11EdgeS000G021082P04LogY) = N3.frac (29856537622384453620025) (858812152005097385627961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P04LogY ^ 2) = (q11EdgeS000G021082P04LogY * q11EdgeS000G021082P04LogY) := pow_two q11EdgeS000G021082P04LogY
  have hBridge10 : (q11EdgeS000G021082P04LogY ^ 2) = N3.frac (29856537622384453620025) (858812152005097385627961) := hBridge9.trans hBridge8
  have hInt11 : (467187167123493898409976668425370996916805900162495096635722653303391811948861002411821361573038086209195695398079515801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (858812152005097385627961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (401226016386492877803604552479566208119916258505032732869447081898740897414554574392575664236108629961972612133799196285974291382524691206911761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23724507852680640670248109758084592319569419829776482605243713094257558115641346276337859282077504698476572265625 : Int) * (29856537622384453620025 : Int) * (401226016386492877803604552479566208119916258505032732869447081898740897414554574392575664236108629961972612133799196285974291382524691206911761 : Int) = (708331661276114954649600596772551077359165778515869163857134082501872204583957094015486037188791573350901290218182854153923047119140625 : Int) * 467187167123493898409976668425370996916805900162495096635722653303391811948861002411821361573038086209195695398079515801 * 858812152005097385627961 := rfl
  have hBridge15 : (q11EdgeS000G021082P04LogP5 * (q11EdgeS000G021082P04LogY ^ 2)) = N3.frac (708331661276114954649600596772551077359165778515869163857134082501872204583957094015486037188791573350901290218182854153923047119140625) (401226016386492877803604552479566208119916258505032732869447081898740897414554574392575664236108629961972612133799196285974291382524691206911761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (401226016386492877803604552479566208119916258505032732869447081898740897414554574392575664236108629961972612133799196285974291382524691206911761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (401226016386492877803604552479566208119916258505032732869447081898740897414554574392575664236108629961972612133799196285974291382524691206911761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (708331661276114954649600596772551077359165778515869163857134082501872204583957094015486037188791573350901290218182854153923047119140625 : Int) * 401226016386492877803604552479566208119916258505032732869447081898740897414554574392575664236108629961972612133799196285974291382524691206911761 = (708331661276114954649600596772551077359165778515869163857134082501872204583957094015486037188791573350901290218182854153923047119140625 : Int) * 401226016386492877803604552479566208119916258505032732869447081898740897414554574392575664236108629961972612133799196285974291382524691206911761 := rfl
  have hBridge19 : (q11EdgeS000G021082P04LogP5 * (q11EdgeS000G021082P04LogY ^ 2)) = q11EdgeS000G021082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P04LogY ^ 2) 5 q11EdgeS000G021082P04LogP5 q11EdgeS000G021082P04LogP6 q11EdgeS000G021082P04LogP5_exact hBridge19
def q11EdgeS000G021082P04LogPositive : QI := ⟨((1109378074605 : Rat) / 1099511627776), ((1109378076107 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G021082P04LogPositive_exact : logPos q11EdgeS000G021082P04LogArgument q11EdgeS000G021082P04LogK = q11EdgeS000G021082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G021082P04LogArgument q11EdgeS000G021082P04LogK q11EdgeS000G021082P04LogDown q11EdgeS000G021082P04LogUp q11EdgeS000G021082P04LogY q11EdgeS000G021082P04LogH0 q11EdgeS000G021082P04LogP6 q11EdgeS000G021082P04LogPositive
    q11EdgeS000G021082P04LogDown_exact q11EdgeS000G021082P04LogUp_exact q11EdgeS000G021082P04LogY_exact q11EdgeS000G021082P04LogH0_exact q11EdgeS000G021082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082P04LogDown = N3.frac (376965369643) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G021082P04LogUp = N3.frac (753930739287) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G021082P04LogY = N3.frac (-172790444245) (926721183531) := rfl
  have hBridge7 : q11EdgeS000G021082P04LogH0 = N3.frac (12133066748897887602841546018172756177365325980424604587166037978868320766030402838977101576582647863714954735401509572884) (11991137289503010059189401156251188920864684770837374146983548101453723173354099061903414947041310879369356181884040905559) := rfl
  have hBridge8 : q11EdgeS000G021082P04LogP6 = N3.frac (708331661276114954649600596772551077359165778515869163857134082501872204583957094015486037188791573350901290218182854153923047119140625) (401226016386492877803604552479566208119916258505032732869447081898740897414554574392575664236108629961972612133799196285974291382524691206911761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (376965369643 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 376965369642 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G021082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (926721183531 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 926721183530 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-172790444245 : Int) * 1 < (0 : Int) * 926721183531 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172790444244 rfl
  have hBridge16 : q11EdgeS000G021082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G021082P04LogY) = N3.frac (172790444245) (926721183531) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-172790444245) (926721183531))
  have hInt18 : (926721183531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (11991137289503010059189401156251188920864684770837374146983548101453723173354099061903414947041310879369356181884040905559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11112440940810936864839000202012241655869595370731642883420855250164862400837151765597349533332719304878876131769069689400453477148829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-172790444245 : Int) * (12133066748897887602841546018172756177365325980424604587166037978868320766030402838977101576582647863714954735401509572884 : Int) * (11112440940810936864839000202012241655869595370731642883420855250164862400837151765597349533332719304878876131769069689400453477148829 : Int) = (-2096477993596303863037068860822681383043022689816807600344884527945199067519552011723162582800205613329707244780093267542246565852580 : Int) * 926721183531 * 11991137289503010059189401156251188920864684770837374146983548101453723173354099061903414947041310879369356181884040905559 := rfl
  have hBridge22 : (q11EdgeS000G021082P04LogY * q11EdgeS000G021082P04LogH0) = N3.frac (-2096477993596303863037068860822681383043022689816807600344884527945199067519552011723162582800205613329707244780093267542246565852580) (11112440940810936864839000202012241655869595370731642883420855250164862400837151765597349533332719304878876131769069689400453477148829) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11112440940810936864839000202012241655869595370731642883420855250164862400837151765597349533332719304878876131769069689400453477148829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11112440940810936864839000202012241655869595370731642883420855250164862400837151765597349533332719304878876131769069689400453477148829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2096477993596303863037068860822681383043022689816807600344884527945199067519552011723162582800205613329707244780093267542246565852580 : Int) * (11112440940810936864839000202012241655869595370731642883420855250164862400837151765597349533332719304878876131769069689400453477148829 : Int) = (-4192955987192607726074137721645362766086045379633615200689769055890398135039104023446325165600411226659414489560186535084493131705160 : Int) * 1 * 11112440940810936864839000202012241655869595370731642883420855250164862400837151765597349533332719304878876131769069689400453477148829 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G021082P04LogY * q11EdgeS000G021082P04LogH0)) = N3.frac (-4192955987192607726074137721645362766086045379633615200689769055890398135039104023446325165600411226659414489560186535084493131705160) (11112440940810936864839000202012241655869595370731642883420855250164862400837151765597349533332719304878876131769069689400453477148829) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (926721183531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (401226016386492877803604552479566208119916258505032732869447081898740897414554574392575664236108629961972612133799196285974291382524691206911761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (371824648769119079640458570651763197082362657454393278924669365446775451150729073126277704980355058584242186640042002509634674845452336086099575961403408091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (172790444245 : Int) * (708331661276114954649600596772551077359165778515869163857134082501872204583957094015486037188791573350901290218182854153923047119140625 : Int) * (371824648769119079640458570651763197082362657454393278924669365446775451150729073126277704980355058584242186640042002509634674845452336086099575961403408091 : Int) = (122392942424698766621592515428146213878843616292358309605170895828028979274279471674955063275445886894014737207943488345898406921260376036376953125 : Int) * 926721183531 * 401226016386492877803604552479566208119916258505032732869447081898740897414554574392575664236108629961972612133799196285974291382524691206911761 := rfl
  have hBridge32 : ((-q11EdgeS000G021082P04LogY) * q11EdgeS000G021082P04LogP6) = N3.frac (122392942424698766621592515428146213878843616292358309605170895828028979274279471674955063275445886894014737207943488345898406921260376036376953125) (371824648769119079640458570651763197082362657454393278924669365446775451150729073126277704980355058584242186640042002509634674845452336086099575961403408091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (926721183531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (926721183531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (858812152005097385627961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-172790444245 : Int) * (-172790444245 : Int) * (858812152005097385627961 : Int) = (29856537622384453620025 : Int) * 926721183531 * 926721183531 := rfl
  have hBridge37 : (q11EdgeS000G021082P04LogY * q11EdgeS000G021082P04LogY) = N3.frac (29856537622384453620025) (858812152005097385627961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G021082P04LogY ^ 2) = (q11EdgeS000G021082P04LogY * q11EdgeS000G021082P04LogY) := pow_two q11EdgeS000G021082P04LogY
  have hBridge39 : (q11EdgeS000G021082P04LogY ^ 2) = N3.frac (29856537622384453620025) (858812152005097385627961) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (858812152005097385627961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (858812152005097385627961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 858812152005097385627961 - (29856537622384453620025 : Int) * 1) * (858812152005097385627961 : Int) = (828955614382712932007936 : Int) * 1 * 858812152005097385627961 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G021082P04LogY ^ 2)) = N3.frac (828955614382712932007936) (858812152005097385627961) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (371824648769119079640458570651763197082362657454393278924669365446775451150729073126277704980355058584242186640042002509634674845452336086099575961403408091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (858812152005097385627961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (358898193794086078477816708835878398217317535484024558159305738685399732469058096204994373270008563847061010209362303386107271665695015162349792691608354816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (828955614382712932007936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (122392942424698766621592515428146213878843616292358309605170895828028979274279471674955063275445886894014737207943488345898406921260376036376953125 : Int) * 858812152005097385627961 * (358898193794086078477816708835878398217317535484024558159305738685399732469058096204994373270008563847061010209362303386107271665695015162349792691608354816 : Int) = (122392942424698766621592515428146213878843616292358309605170895828028979274279471674955063275445886894014737207943488345898406921260376036376953125 : Int) * 371824648769119079640458570651763197082362657454393278924669365446775451150729073126277704980355058584242186640042002509634674845452336086099575961403408091 * (828955614382712932007936 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G021082P04LogY) * q11EdgeS000G021082P04LogP6) / ((1 : Rat) - (q11EdgeS000G021082P04LogY ^ 2))) = N3.frac (122392942424698766621592515428146213878843616292358309605170895828028979274279471674955063275445886894014737207943488345898406921260376036376953125) (358898193794086078477816708835878398217317535484024558159305738685399732469058096204994373270008563847061010209362303386107271665695015162349792691608354816) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (358898193794086078477816708835878398217317535484024558159305738685399732469058096204994373270008563847061010209362303386107271665695015162349792691608354816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (179449096897043039238908354417939199108658767742012279079652869342699866234529048102497186635004281923530505104681151693053635832847507581174896345804177408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (122392942424698766621592515428146213878843616292358309605170895828028979274279471674955063275445886894014737207943488345898406921260376036376953125 : Int) * (179449096897043039238908354417939199108658767742012279079652869342699866234529048102497186635004281923530505104681151693053635832847507581174896345804177408 : Int) = (122392942424698766621592515428146213878843616292358309605170895828028979274279471674955063275445886894014737207943488345898406921260376036376953125 : Int) * 1 * 358898193794086078477816708835878398217317535484024558159305738685399732469058096204994373270008563847061010209362303386107271665695015162349792691608354816 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G021082P04LogY) * q11EdgeS000G021082P04LogP6) / ((1 : Rat) - (q11EdgeS000G021082P04LogY ^ 2)))) = N3.frac (122392942424698766621592515428146213878843616292358309605170895828028979274279471674955063275445886894014737207943488345898406921260376036376953125) (179449096897043039238908354417939199108658767742012279079652869342699866234529048102497186635004281923530505104681151693053635832847507581174896345804177408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G021082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G021082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G021082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G021082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((753930739287 : Int) * 549755813888 - (376965369643 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G021082P04LogUp - q11EdgeS000G021082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (753930739286 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (376965369643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (753930739286 : Int) = (1 : Int) * 1099511627776 * (376965369643 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G021082P04LogUp - q11EdgeS000G021082P04LogDown) / q11EdgeS000G021082P04LogDown) = N3.frac (1) (753930739286) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (11112440940810936864839000202012241655869595370731642883420855250164862400837151765597349533332719304878876131769069689400453477148829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (179449096897043039238908354417939199108658767742012279079652869342699866234529048102497186635004281923530505104681151693053635832847507581174896345804177408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (13817580461072314021395943290181318331366725116134945489133270939387889700058736703892283370895329708111848893060448680365129959129258083750467018626921660416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-4192955987192607726074137721645362766086045379633615200689769055890398135039104023446325165600411226659414489560186535084493131705160 : Int) * 179449096897043039238908354417939199108658767742012279079652869342699866234529048102497186635004281923530505104681151693053635832847507581174896345804177408 - (122392942424698766621592515428146213878843616292358309605170895828028979274279471674955063275445886894014737207943488345898406921260376036376953125 : Int) * 11112440940810936864839000202012241655869595370731642883420855250164862400837151765597349533332719304878876131769069689400453477148829) * (13817580461072314021395943290181318331366725116134945489133270939387889700058736703892283370895329708111848893060448680365129959129258083750467018626921660416 : Int) = (-5213661619088640696903269972142332808592884163487125615757310159486680394884964710971788082111165990204838887662045216026343660488713306856170675734523615265 : Int) * 11112440940810936864839000202012241655869595370731642883420855250164862400837151765597349533332719304878876131769069689400453477148829 * 179449096897043039238908354417939199108658767742012279079652869342699866234529048102497186635004281923530505104681151693053635832847507581174896345804177408 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G021082P04LogY * q11EdgeS000G021082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G021082P04LogY) * q11EdgeS000G021082P04LogP6) / ((1 : Rat) - (q11EdgeS000G021082P04LogY ^ 2))))) = N3.frac (-5213661619088640696903269972142332808592884163487125615757310159486680394884964710971788082111165990204838887662045216026343660488713306856170675734523615265) (13817580461072314021395943290181318331366725116134945489133270939387889700058736703892283370895329708111848893060448680365129959129258083750467018626921660416) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G021082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (13817580461072314021395943290181318331366725116134945489133270939387889700058736703892283370895329708111848893060448680365129959129258083750467018626921660416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (6588735800300747881601306576815280118640291746203873390738139600461907243756645538278714833686508993202137419252609577353062610211018602252229222596608000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5213661619088640696903269972142332808592884163487125615757310159486680394884964710971788082111165990204838887662045216026343660488713306856170675734523615265 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 13817580461072314021395943290181318331366725116134945489133270939387889700058736703892283370895329708111848893060448680365129959129258083750467018626921660416) * (6588735800300747881601306576815280118640291746203873390738139600461907243756645538278714833686508993202137419252609577353062610211018602252229222596608000000000000000000000 : Int) = (6647859696586745508406499068527865514432785310202276410121879222019657403573153472768396232582576930618439585408087241730996371909623976056865388279247444085190943248611947 : Int) * 13817580461072314021395943290181318331366725116134945489133270939387889700058736703892283370895329708111848893060448680365129959129258083750467018626921660416 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G021082P04LogY * q11EdgeS000G021082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G021082P04LogY) * q11EdgeS000G021082P04LogP6) / ((1 : Rat) - (q11EdgeS000G021082P04LogY ^ 2))))) + ((q11EdgeS000G021082P04LogK : Rat) * L2.lo)) = N3.frac (6647859696586745508406499068527865514432785310202276410121879222019657403573153472768396232582576930618439585408087241730996371909623976056865388279247444085190943248611947) (6588735800300747881601306576815280118640291746203873390738139600461907243756645538278714833686508993202137419252609577353062610211018602252229222596608000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (11112440940810936864839000202012241655869595370731642883420855250164862400837151765597349533332719304878876131769069689400453477148829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (179449096897043039238908354417939199108658767742012279079652869342699866234529048102497186635004281923530505104681151693053635832847507581174896345804177408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (13817580461072314021395943290181318331366725116134945489133270939387889700058736703892283370895329708111848893060448680365129959129258083750467018626921660416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-4192955987192607726074137721645362766086045379633615200689769055890398135039104023446325165600411226659414489560186535084493131705160 : Int) * 179449096897043039238908354417939199108658767742012279079652869342699866234529048102497186635004281923530505104681151693053635832847507581174896345804177408 + (122392942424698766621592515428146213878843616292358309605170895828028979274279471674955063275445886894014737207943488345898406921260376036376953125 : Int) * 11112440940810936864839000202012241655869595370731642883420855250164862400837151765597349533332719304878876131769069689400453477148829) * (13817580461072314021395943290181318331366725116134945489133270939387889700058736703892283370895329708111848893060448680365129959129258083750467018626921660416 : Int) = (-5213661600240127563499659912417085432658367226145208706734130480290362437368501902732749444168086245786172305983775686003046455220358640982072766132472834015 : Int) * 11112440940810936864839000202012241655869595370731642883420855250164862400837151765597349533332719304878876131769069689400453477148829 * 179449096897043039238908354417939199108658767742012279079652869342699866234529048102497186635004281923530505104681151693053635832847507581174896345804177408 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G021082P04LogY * q11EdgeS000G021082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G021082P04LogY) * q11EdgeS000G021082P04LogP6) / ((1 : Rat) - (q11EdgeS000G021082P04LogY ^ 2))))) = N3.frac (-5213661600240127563499659912417085432658367226145208706734130480290362437368501902732749444168086245786172305983775686003046455220358640982072766132472834015) (13817580461072314021395943290181318331366725116134945489133270939387889700058736703892283370895329708111848893060448680365129959129258083750467018626921660416) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (13817580461072314021395943290181318331366725116134945489133270939387889700058736703892283370895329708111848893060448680365129959129258083750467018626921660416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (753930739286 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (13817580461072314021395943290181318331366725116134945489133270939387889700058736703892283370895329708111848893060448680365129959129258083750467018626921660416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5213661600240127563499659912417085432658367226145208706734130480290362437368501902732749444168086245786172305983775686003046455220358640982072766132472834015 : Int) * 753930739286 + (1 : Int) * 13817580461072314021395943290181318331366725116134945489133270939387889700058736703892283370895329708111848893060448680365129959129258083750467018626921660416) * (13817580461072314021395943290181318331366725116134945489133270939387889700058736703892283370895329708111848893060448680365129959129258083750467018626921660416 : Int) = (-5213661600221800176458566365324501389839942917164622928087841046008131251229439637406694169983755004512593467724113877531808129099275827977814063842669422559 : Int) * 13817580461072314021395943290181318331366725116134945489133270939387889700058736703892283370895329708111848893060448680365129959129258083750467018626921660416 * 753930739286 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G021082P04LogY * q11EdgeS000G021082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G021082P04LogY) * q11EdgeS000G021082P04LogP6) / ((1 : Rat) - (q11EdgeS000G021082P04LogY ^ 2))))) + ((q11EdgeS000G021082P04LogUp - q11EdgeS000G021082P04LogDown) / q11EdgeS000G021082P04LogDown)) = N3.frac (-5213661600221800176458566365324501389839942917164622928087841046008131251229439637406694169983755004512593467724113877531808129099275827977814063842669422559) (13817580461072314021395943290181318331366725116134945489133270939387889700058736703892283370895329708111848893060448680365129959129258083750467018626921660416) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G021082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (13817580461072314021395943290181318331366725116134945489133270939387889700058736703892283370895329708111848893060448680365129959129258083750467018626921660416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (6588735800300747881601306576815280118640291746203873390738139600461907243756645538278714833686508993202137419252609577353062610211018602252229222596608000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5213661600221800176458566365324501389839942917164622928087841046008131251229439637406694169983755004512593467724113877531808129099275827977814063842669422559 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 13817580461072314021395943290181318331366725116134945489133270939387889700058736703892283370895329708111848893060448680365129959129258083750467018626921660416) * (6588735800300747881601306576815280118640291746203873390738139600461907243756645538278714833686508993202137419252609577353062610211018602252229222596608000000000000000000000 : Int) = (6647859705583156126460096884871161587772120338327498294054089459384816931653994353850868886699936310911346340225917326489163271197590883672091595921856424680541654135211413 : Int) * 13817580461072314021395943290181318331366725116134945489133270939387889700058736703892283370895329708111848893060448680365129959129258083750467018626921660416 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G021082P04LogY * q11EdgeS000G021082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G021082P04LogY) * q11EdgeS000G021082P04LogP6) / ((1 : Rat) - (q11EdgeS000G021082P04LogY ^ 2))))) + ((q11EdgeS000G021082P04LogUp - q11EdgeS000G021082P04LogDown) / q11EdgeS000G021082P04LogDown)) + ((q11EdgeS000G021082P04LogK : Rat) * L2.hi)) = N3.frac (6647859705583156126460096884871161587772120338327498294054089459384816931653994353850868886699936310911346340225917326489163271197590883672091595921856424680541654135211413) (6588735800300747881601306576815280118640291746203873390738139600461907243756645538278714833686508993202137419252609577353062610211018602252229222596608000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6588735800300747881601306576815280118640291746203873390738139600461907243756645538278714833686508993202137419252609577353062610211018602252229222596608000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1109378074605 : Int) * 6588735800300747881601306576815280118640291746203873390738139600461907243756645538278714833686508993202137419252609577353062610211018602252229222596608000000000000000000000 ≤ (6647859696586745508406499068527865514432785310202276410121879222019657403573153472768396232582576930618439585408087241730996371909623976056865388279247444085190943248611947 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1880560301896488294842193027904569782919655503523036254771387347717899107942142686822908278422079172076909344542405976785509751944941473688687242455997227054159298530639872 rfl
  have hInt115 : (6647859696586745508406499068527865514432785310202276410121879222019657403573153472768396232582576930618439585408087241730996371909623976056865388279247444085190943248611947 : Int) * 1099511627776 < ((1109378074605 : Int)+1) * 6588735800300747881601306576815280118640291746203873390738139600461907243756645538278714833686508993202137419252609577353062610211018602252229222596608000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4708175498404259586759113548910710335720636242680837135966752252744008135814502851455806555264429821125228074710203600567552858266077128563541980140610772945840701469360127 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G021082P04LogY * q11EdgeS000G021082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G021082P04LogY) * q11EdgeS000G021082P04LogP6) / ((1 : Rat) - (q11EdgeS000G021082P04LogY ^ 2))))) + ((q11EdgeS000G021082P04LogK : Rat) * L2.lo))) = N3.frac (1109378074605) 1099511627776 := root129_rdn_cert (1109378074605 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6588735800300747881601306576815280118640291746203873390738139600461907243756645538278714833686508993202137419252609577353062610211018602252229222596608000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1109378076107 : Int)-1) * 6588735800300747881601306576815280118640291746203873390738139600461907243756645538278714833686508993202137419252609577353062610211018602252229222596608000000000000000000000 < (6647859705583156126460096884871161587772120338327498294054089459384816931653994353850868886699936310911346340225917326489163271197590883672091595921856424680541654135211413 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3846206847875465872137582850610444487219199614990894479641737084476464707052742562056783679608602032006729887011565115833681786844397340672996034817446931577902305523007487 rfl
  have hInt119 : (6647859705583156126460096884871161587772120338327498294054089459384816931653994353850868886699936310911346340225917326489163271197590883672091595921856424680541654135211413 : Int) * 1099511627776 ≤ (1109378076107 : Int) * 6588735800300747881601306576815280118640291746203873390738139600461907243756645538278714833686508993202137419252609577353062610211018602252229222596608000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2742528952425282009463723726204835631421092131212978911096402515985442536703902976221931154077906961195407532241044461519380823366621261579233187779161068422097694476992512 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G021082P04LogY * q11EdgeS000G021082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G021082P04LogY) * q11EdgeS000G021082P04LogP6) / ((1 : Rat) - (q11EdgeS000G021082P04LogY ^ 2))))) + ((q11EdgeS000G021082P04LogUp - q11EdgeS000G021082P04LogDown) / q11EdgeS000G021082P04LogDown)) + ((q11EdgeS000G021082P04LogK : Rat) * L2.hi))) = N3.frac (1109378076107) 1099511627776 := root129_rup_cert (1109378076107 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G021082P04LogPositive.lo = N3.frac (1109378074605) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G021082P04LogPositive.hi = N3.frac (1109378076107) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1109378074605 : Int) * 1099511627776 = (1109378074605 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G021082P04LogY * q11EdgeS000G021082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G021082P04LogY) * q11EdgeS000G021082P04LogP6) / ((1 : Rat) - (q11EdgeS000G021082P04LogY ^ 2))))) + ((q11EdgeS000G021082P04LogK : Rat) * L2.lo))) = q11EdgeS000G021082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1109378076107 : Int) * 1099511627776 = (1109378076107 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G021082P04LogY * q11EdgeS000G021082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G021082P04LogY) * q11EdgeS000G021082P04LogP6) / ((1 : Rat) - (q11EdgeS000G021082P04LogY ^ 2))))) + ((q11EdgeS000G021082P04LogUp - q11EdgeS000G021082P04LogDown) / q11EdgeS000G021082P04LogDown)) + ((q11EdgeS000G021082P04LogK : Rat) * L2.hi))) = q11EdgeS000G021082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G021082P04LogValue : QI := ⟨((1109378074605 : Rat) / 1099511627776), ((1109378076107 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G021082P04LogValue_exact : logI q11EdgeS000G021082P04LogArgument = q11EdgeS000G021082P04LogValue := by
  refine q11LogI082_exact q11EdgeS000G021082P04LogArgument q11EdgeS000G021082P04LogK q11EdgeS000G021082P04LogPositive q11EdgeS000G021082P04LogValue q11EdgeS000G021082P04LogK_exact q11EdgeS000G021082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082P04LogArgument = N3.frac (267995724038032199479029406121841792985481) (97709378136278240986551522360162025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97709378136278240986551522360162025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97709378136278240986551522360162024999999 rfl
  have hInt7 : (0 : Int) * 97709378136278240986551522360162025000000 < (267995724038032199479029406121841792985481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 267995724038032199479029406121841792985480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G021082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G021082P04LogPositive.lo = N3.frac (1109378074605) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G021082P04LogPositive.hi = N3.frac (1109378076107) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G021082P04LogValue.lo = N3.frac (1109378074605) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G021082P04LogValue.hi = N3.frac (1109378076107) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1109378074605 : Int) * 1099511627776 = (1109378074605 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G021082P04LogPositive.lo = q11EdgeS000G021082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1109378076107 : Int) * 1099511627776 = (1109378076107 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G021082P04LogPositive.hi = q11EdgeS000G021082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G021082P04AtanMagnitude : Rat := ((517548488887466394691 : Rat) / 11801935787500000000)
def q11EdgeS000G021082P04AtanReduced : Rat := ((11801935787500000000 : Rat) / 517548488887466394691)
def q11EdgeS000G021082P04AtanRatio : Rat := ((11801935787500000000 : Rat) / 517548488887466394691)
def q11EdgeS000G021082P04AtanDown : Rat := ((6268188347 : Rat) / 274877906944)
def q11EdgeS000G021082P04AtanUp : Rat := ((25072753389 : Rat) / 1099511627776)
def q11EdgeS000G021082P04AtanIndex : Nat := 0
theorem q11EdgeS000G021082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G021082P04AtanArgument = q11EdgeS000G021082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G021082P04AtanArgument = N3.frac (517548488887466394691) (11801935787500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11801935787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11801935787499999999 rfl
  have hInt5 : (0 : Int) * 11801935787500000000 ≤ (517548488887466394691 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 517548488887466394691 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G021082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G021082P04AtanMagnitude = N3.frac (517548488887466394691) (11801935787500000000) := rfl
  have hInt8 : (11801935787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11801935787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (517548488887466394691 : Int) * 11801935787500000000 = (517548488887466394691 : Int) * 11801935787500000000 := rfl
  have hBridge11 : q11EdgeS000G021082P04AtanArgument = q11EdgeS000G021082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G021082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G021082P04AtanMagnitude = q11EdgeS000G021082P04AtanReduced := by
  have hBridge1 : q11EdgeS000G021082P04AtanMagnitude = N3.frac (517548488887466394691) (11801935787500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11801935787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11801935787499999999 rfl
  have hInt5 : (1 : Int) * 11801935787500000000 < (517548488887466394691 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 505746553099966394690 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G021082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (11801935787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (517548488887466394691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (517548488887466394691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 11801935787500000000 * (517548488887466394691 : Int) = (11801935787500000000 : Int) * 1 * (517548488887466394691 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G021082P04AtanMagnitude) = N3.frac (11801935787500000000) (517548488887466394691) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G021082P04AtanReduced = N3.frac (11801935787500000000) (517548488887466394691) := rfl
  have hInt14 : (517548488887466394691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (517548488887466394691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11801935787500000000 : Int) * 517548488887466394691 = (11801935787500000000 : Int) * 517548488887466394691 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G021082P04AtanMagnitude) = q11EdgeS000G021082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G021082P04AtanIndex_exact : atIdx q11EdgeS000G021082P04AtanReduced = q11EdgeS000G021082P04AtanIndex := by
  have hBridge1 : q11EdgeS000G021082P04AtanReduced = N3.frac (11801935787500000000) (517548488887466394691) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (517548488887466394691 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 517548488887466394690 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (11801935787500000000 : Int) * 8 < (1 : Int) * 517548488887466394691 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 423133002587466394690 rfl
  have hBridge13 : q11EdgeS000G021082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G021082P04AtanIndex]
theorem q11EdgeS000G021082P04AtanRatio_exact : (q11EdgeS000G021082P04AtanReduced - (q11EdgeS000G021082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G021082P04AtanReduced * ((q11EdgeS000G021082P04AtanIndex : Rat) / 4)) = q11EdgeS000G021082P04AtanRatio := by
  have hBridge1 : q11EdgeS000G021082P04AtanReduced = N3.frac (11801935787500000000) (517548488887466394691) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G021082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G021082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G021082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G021082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (517548488887466394691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (517548488887466394691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((11801935787500000000 : Int) * 1 - (0 : Int) * 517548488887466394691) * (517548488887466394691 : Int) = (11801935787500000000 : Int) * 517548488887466394691 * 1 := rfl
  have hBridge16 : (q11EdgeS000G021082P04AtanReduced - ((q11EdgeS000G021082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (11801935787500000000) (517548488887466394691) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (517548488887466394691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11801935787500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 517548488887466394691 * 1 := rfl
  have hBridge22 : (q11EdgeS000G021082P04AtanReduced * ((q11EdgeS000G021082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G021082P04AtanReduced * ((q11EdgeS000G021082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (517548488887466394691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (517548488887466394691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (11801935787500000000 : Int) * 1 * (517548488887466394691 : Int) = (11801935787500000000 : Int) * 517548488887466394691 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G021082P04AtanReduced - ((q11EdgeS000G021082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G021082P04AtanReduced * ((q11EdgeS000G021082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (11801935787500000000) (517548488887466394691) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G021082P04AtanRatio = N3.frac (11801935787500000000) (517548488887466394691) := rfl
  have hInt35 : (517548488887466394691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (517548488887466394691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (11801935787500000000 : Int) * 517548488887466394691 = (11801935787500000000 : Int) * 517548488887466394691 := rfl
  have hBridge38 : ((q11EdgeS000G021082P04AtanReduced - ((q11EdgeS000G021082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G021082P04AtanReduced * ((q11EdgeS000G021082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G021082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G021082P04AtanDown_exact : rdn q11EdgeS000G021082P04AtanRatio = q11EdgeS000G021082P04AtanDown := by
  have hBridge1 : q11EdgeS000G021082P04AtanRatio = N3.frac (11801935787500000000) (517548488887466394691) := rfl
  have hInt2 : 0 < (517548488887466394691 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (25072753388 : Int) * 517548488887466394691 ≤ (11801935787500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 414450035375084536892 rfl
  have hInt4 : (11801935787500000000 : Int) * 1099511627776 < ((25072753388 : Int)+1) * 517548488887466394691 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 103098453512381857798 rfl
  have hBridge5 : (rdn q11EdgeS000G021082P04AtanRatio) = N3.frac (25072753388) 1099511627776 := root129_rdn_cert (25072753388 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G021082P04AtanDown = N3.frac (6268188347) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25072753388 : Int) * 274877906944 = (6268188347 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G021082P04AtanRatio) = q11EdgeS000G021082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G021082P04AtanUp_exact : rup q11EdgeS000G021082P04AtanRatio = q11EdgeS000G021082P04AtanUp := by
  have hBridge1 : q11EdgeS000G021082P04AtanRatio = N3.frac (11801935787500000000) (517548488887466394691) := rfl
  have hInt2 : 0 < (517548488887466394691 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((25072753389 : Int)-1) * 517548488887466394691 < (11801935787500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 414450035375084536891 rfl
  have hInt4 : (11801935787500000000 : Int) * 1099511627776 ≤ (25072753389 : Int) * 517548488887466394691 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 103098453512381857799 rfl
  have hBridge5 : (rup q11EdgeS000G021082P04AtanRatio) = N3.frac (25072753389) 1099511627776 := root129_rup_cert (25072753389 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G021082P04AtanUp = N3.frac (25072753389) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25072753389 : Int) * 1099511627776 = (25072753389 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G021082P04AtanRatio) = q11EdgeS000G021082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G021082P04AtanH0 : Rat := ((8531518371780013830381825647420338563681757368946134133102437794982890803077998157860282519274079807824587746393309213 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS000G021082P04AtanH1 : Rat := ((37632684114116903067678257583873939057501813174568268102442393912137480084410128382775302832603 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS000G021082P04AtanH2 : Rat := ((298820901417002263582258037307805505979201602585420876441920690392639853 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS000G021082P04AtanH3 : Rat := ((564961595016754473739189852790773133526876055759 : Rat) / (693 * 2 ^ 152))
def q11EdgeS000G021082P04AtanH4 : Rat := ((830782889318676358278815 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G021082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G021082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G021082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G021082P04AtanP1 : Rat := ((39290185153466592409 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G021082P04AtanP2 : Rat := ((1543718649393686637690406315630136423281 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G021082P04AtanP3 : Rat := ((60652991559537326587556919070579694816358349453730325473929 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G021082P04AtanP4 : Rat := ((2383067268485868010084562204347220816670713704065390349280502750975371598804961 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G021082P04AtanP5 : Rat := ((93631154211975637177753991133029519560604930498688971309379476995344342655333276958900621274141049 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G021082P04AtanP6 : Rat := ((3678785385121306180440320893501528273282927806978081582523285355150358596385537913261507591581850221119543618458697041 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G021082P04AtanH6_exact : hsum (-q11EdgeS000G021082P04AtanDown ^ 2) 6 0 = q11EdgeS000G021082P04AtanH6 := by
  have hBridge1 : q11EdgeS000G021082P04AtanDown = N3.frac (6268188347) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6268188347 : Int) * (6268188347 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (39290185153466592409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G021082P04AtanDown * q11EdgeS000G021082P04AtanDown) = N3.frac (39290185153466592409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P04AtanDown ^ 2) = (q11EdgeS000G021082P04AtanDown * q11EdgeS000G021082P04AtanDown) := pow_two q11EdgeS000G021082P04AtanDown
  have hBridge8 : (q11EdgeS000G021082P04AtanDown ^ 2) = N3.frac (39290185153466592409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082P04AtanDown ^ 2)) = N3.frac (-39290185153466592409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (39290185153466592409) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G021082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G021082P04AtanH5_exact : hsum (-q11EdgeS000G021082P04AtanDown ^ 2) 5 1 = q11EdgeS000G021082P04AtanH5 := by
  have hBridge1 : q11EdgeS000G021082P04AtanDown = N3.frac (6268188347) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6268188347 : Int) * (6268188347 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (39290185153466592409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G021082P04AtanDown * q11EdgeS000G021082P04AtanDown) = N3.frac (39290185153466592409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P04AtanDown ^ 2) = (q11EdgeS000G021082P04AtanDown * q11EdgeS000G021082P04AtanDown) := pow_two q11EdgeS000G021082P04AtanDown
  have hBridge8 : (q11EdgeS000G021082P04AtanDown ^ 2) = N3.frac (39290185153466592409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082P04AtanDown ^ 2)) = N3.frac (-39290185153466592409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (39290185153466592409) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-39290185153466592409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G021082P04AtanDown ^ 2)) * q11EdgeS000G021082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G021082P04AtanDown ^ 2)) * q11EdgeS000G021082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G021082P04AtanDown ^ 2)) * q11EdgeS000G021082P04AtanH6)) = q11EdgeS000G021082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082P04AtanDown ^ 2) 5 0 q11EdgeS000G021082P04AtanH6 q11EdgeS000G021082P04AtanH5 q11EdgeS000G021082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f4205c6350affd59 : q11EdgeS000G021082P04AtanH4 = N3.frac (830782889318676358278815) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G021082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P04AtanH4_exact : hsum (-q11EdgeS000G021082P04AtanDown ^ 2) 4 2 = q11EdgeS000G021082P04AtanH4 := by
  have hBridge1 : q11EdgeS000G021082P04AtanDown = N3.frac (6268188347) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6268188347 : Int) * (6268188347 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (39290185153466592409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G021082P04AtanDown * q11EdgeS000G021082P04AtanDown) = N3.frac (39290185153466592409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P04AtanDown ^ 2) = (q11EdgeS000G021082P04AtanDown * q11EdgeS000G021082P04AtanDown) := pow_two q11EdgeS000G021082P04AtanDown
  have hBridge8 : (q11EdgeS000G021082P04AtanDown ^ 2) = N3.frac (39290185153466592409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082P04AtanDown ^ 2)) = N3.frac (-39290185153466592409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (39290185153466592409) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082P04AtanH4 = N3.frac (830782889318676358278815) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f4205c6350affd59
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-39290185153466592409 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-39290185153466592409 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G021082P04AtanDown ^ 2)) * q11EdgeS000G021082P04AtanH5) = N3.frac (-39290185153466592409) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-39290185153466592409 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830782889318676358278815 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G021082P04AtanDown ^ 2)) * q11EdgeS000G021082P04AtanH5)) = N3.frac (830782889318676358278815) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830782889318676358278815 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830782889318676358278815 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G021082P04AtanDown ^ 2)) * q11EdgeS000G021082P04AtanH5)) = q11EdgeS000G021082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082P04AtanDown ^ 2) 4 1 q11EdgeS000G021082P04AtanH5 q11EdgeS000G021082P04AtanH4 q11EdgeS000G021082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_dba7c760097538a2 : q11EdgeS000G021082P04AtanH3 = N3.frac (564961595016754473739189852790773133526876055759) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G021082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P04AtanH3_exact : hsum (-q11EdgeS000G021082P04AtanDown ^ 2) 3 3 = q11EdgeS000G021082P04AtanH3 := by
  have hBridge1 : q11EdgeS000G021082P04AtanDown = N3.frac (6268188347) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6268188347 : Int) * (6268188347 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (39290185153466592409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G021082P04AtanDown * q11EdgeS000G021082P04AtanDown) = N3.frac (39290185153466592409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P04AtanDown ^ 2) = (q11EdgeS000G021082P04AtanDown * q11EdgeS000G021082P04AtanDown) := pow_two q11EdgeS000G021082P04AtanDown
  have hBridge8 : (q11EdgeS000G021082P04AtanDown ^ 2) = N3.frac (39290185153466592409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082P04AtanDown ^ 2)) = N3.frac (-39290185153466592409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (39290185153466592409) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082P04AtanH3 = N3.frac (564961595016754473739189852790773133526876055759) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_dba7c760097538a2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082P04AtanH4 = N3.frac (830782889318676358278815) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f4205c6350affd59
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-39290185153466592409 : Int) * (830782889318676358278815 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-32641613543662737127341587318134354384515335 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G021082P04AtanDown ^ 2)) * q11EdgeS000G021082P04AtanH4) = N3.frac (-32641613543662737127341587318134354384515335) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-32641613543662737127341587318134354384515335 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564961595016754473739189852790773133526876055759 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G021082P04AtanDown ^ 2)) * q11EdgeS000G021082P04AtanH4)) = N3.frac (564961595016754473739189852790773133526876055759) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564961595016754473739189852790773133526876055759 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564961595016754473739189852790773133526876055759 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G021082P04AtanDown ^ 2)) * q11EdgeS000G021082P04AtanH4)) = q11EdgeS000G021082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082P04AtanDown ^ 2) 3 2 q11EdgeS000G021082P04AtanH4 q11EdgeS000G021082P04AtanH3 q11EdgeS000G021082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4ac9c845c81bf8d8 : q11EdgeS000G021082P04AtanH2 = N3.frac (298820901417002263582258037307805505979201602585420876441920690392639853) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G021082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P04AtanH2_exact : hsum (-q11EdgeS000G021082P04AtanDown ^ 2) 2 4 = q11EdgeS000G021082P04AtanH2 := by
  have hBridge1 : q11EdgeS000G021082P04AtanDown = N3.frac (6268188347) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6268188347 : Int) * (6268188347 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (39290185153466592409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G021082P04AtanDown * q11EdgeS000G021082P04AtanDown) = N3.frac (39290185153466592409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P04AtanDown ^ 2) = (q11EdgeS000G021082P04AtanDown * q11EdgeS000G021082P04AtanDown) := pow_two q11EdgeS000G021082P04AtanDown
  have hBridge8 : (q11EdgeS000G021082P04AtanDown ^ 2) = N3.frac (39290185153466592409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082P04AtanDown ^ 2)) = N3.frac (-39290185153466592409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (39290185153466592409) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082P04AtanH2 = N3.frac (298820901417002263582258037307805505979201602585420876441920690392639853) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_4ac9c845c81bf8d8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082P04AtanH3 = N3.frac (564961595016754473739189852790773133526876055759) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_dba7c760097538a2
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-39290185153466592409 : Int) * (564961595016754473739189852790773133526876055759 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-22197445672806092201965195413631786017410954341798245711228010133431 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G021082P04AtanDown ^ 2)) * q11EdgeS000G021082P04AtanH3) = N3.frac (-22197445672806092201965195413631786017410954341798245711228010133431) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-22197445672806092201965195413631786017410954341798245711228010133431 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298820901417002263582258037307805505979201602585420876441920690392639853 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G021082P04AtanDown ^ 2)) * q11EdgeS000G021082P04AtanH3)) = N3.frac (298820901417002263582258037307805505979201602585420876441920690392639853) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298820901417002263582258037307805505979201602585420876441920690392639853 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298820901417002263582258037307805505979201602585420876441920690392639853 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G021082P04AtanDown ^ 2)) * q11EdgeS000G021082P04AtanH3)) = q11EdgeS000G021082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082P04AtanDown ^ 2) 2 3 q11EdgeS000G021082P04AtanH3 q11EdgeS000G021082P04AtanH2 q11EdgeS000G021082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7db276cd0ad612ba : q11EdgeS000G021082P04AtanH1 = N3.frac (37632684114116903067678257583873939057501813174568268102442393912137480084410128382775302832603) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G021082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P04AtanH1_exact : hsum (-q11EdgeS000G021082P04AtanDown ^ 2) 1 5 = q11EdgeS000G021082P04AtanH1 := by
  have hBridge1 : q11EdgeS000G021082P04AtanDown = N3.frac (6268188347) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6268188347 : Int) * (6268188347 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (39290185153466592409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G021082P04AtanDown * q11EdgeS000G021082P04AtanDown) = N3.frac (39290185153466592409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P04AtanDown ^ 2) = (q11EdgeS000G021082P04AtanDown * q11EdgeS000G021082P04AtanDown) := pow_two q11EdgeS000G021082P04AtanDown
  have hBridge8 : (q11EdgeS000G021082P04AtanDown ^ 2) = N3.frac (39290185153466592409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082P04AtanDown ^ 2)) = N3.frac (-39290185153466592409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (39290185153466592409) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082P04AtanH1 = N3.frac (37632684114116903067678257583873939057501813174568268102442393912137480084410128382775302832603) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7db276cd0ad612ba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082P04AtanH2 = N3.frac (298820901417002263582258037307805505979201602585420876441920690392639853) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_4ac9c845c81bf8d8
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-39290185153466592409 : Int) * (298820901417002263582258037307805505979201602585420876441920690392639853 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-11740728544399806562618737931369358729322740378233809313481591931486335216333947493880675877 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G021082P04AtanDown ^ 2)) * q11EdgeS000G021082P04AtanH2) = N3.frac (-11740728544399806562618737931369358729322740378233809313481591931486335216333947493880675877) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-11740728544399806562618737931369358729322740378233809313481591931486335216333947493880675877 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37632684114116903067678257583873939057501813174568268102442393912137480084410128382775302832603 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G021082P04AtanDown ^ 2)) * q11EdgeS000G021082P04AtanH2)) = N3.frac (37632684114116903067678257583873939057501813174568268102442393912137480084410128382775302832603) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37632684114116903067678257583873939057501813174568268102442393912137480084410128382775302832603 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37632684114116903067678257583873939057501813174568268102442393912137480084410128382775302832603 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G021082P04AtanDown ^ 2)) * q11EdgeS000G021082P04AtanH2)) = q11EdgeS000G021082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082P04AtanDown ^ 2) 1 4 q11EdgeS000G021082P04AtanH2 q11EdgeS000G021082P04AtanH1 q11EdgeS000G021082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_906dc4b5c1f87181 : q11EdgeS000G021082P04AtanH0 = N3.frac (8531518371780013830381825647420338563681757368946134133102437794982890803077998157860282519274079807824587746393309213) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G021082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P04AtanH0_exact : hsum (-q11EdgeS000G021082P04AtanDown ^ 2) 0 6 = q11EdgeS000G021082P04AtanH0 := by
  have hBridge1 : q11EdgeS000G021082P04AtanDown = N3.frac (6268188347) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6268188347 : Int) * (6268188347 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (39290185153466592409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G021082P04AtanDown * q11EdgeS000G021082P04AtanDown) = N3.frac (39290185153466592409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P04AtanDown ^ 2) = (q11EdgeS000G021082P04AtanDown * q11EdgeS000G021082P04AtanDown) := pow_two q11EdgeS000G021082P04AtanDown
  have hBridge8 : (q11EdgeS000G021082P04AtanDown ^ 2) = N3.frac (39290185153466592409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082P04AtanDown ^ 2)) = N3.frac (-39290185153466592409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (39290185153466592409) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082P04AtanH0 = N3.frac (8531518371780013830381825647420338563681757368946134133102437794982890803077998157860282519274079807824587746393309213) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_906dc4b5c1f87181
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082P04AtanH1 = N3.frac (37632684114116903067678257583873939057501813174568268102442393912137480084410128382775302832603) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7db276cd0ad612ba
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-39290185153466592409 : Int) * (37632684114116903067678257583873939057501813174568268102442393912137480084410128382775302832603 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-1478595126665574027353974267012800980823666814039160925114495374073318061866515174119516549434735637597627757510627 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G021082P04AtanDown ^ 2)) * q11EdgeS000G021082P04AtanH1) = N3.frac (-1478595126665574027353974267012800980823666814039160925114495374073318061866515174119516549434735637597627757510627) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-1478595126665574027353974267012800980823666814039160925114495374073318061866515174119516549434735637597627757510627 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8531518371780013830381825647420338563681757368946134133102437794982890803077998157860282519274079807824587746393309213 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G021082P04AtanDown ^ 2)) * q11EdgeS000G021082P04AtanH1)) = N3.frac (8531518371780013830381825647420338563681757368946134133102437794982890803077998157860282519274079807824587746393309213) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8531518371780013830381825647420338563681757368946134133102437794982890803077998157860282519274079807824587746393309213 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8531518371780013830381825647420338563681757368946134133102437794982890803077998157860282519274079807824587746393309213 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G021082P04AtanDown ^ 2)) * q11EdgeS000G021082P04AtanH1)) = q11EdgeS000G021082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082P04AtanDown ^ 2) 0 5 q11EdgeS000G021082P04AtanH1 q11EdgeS000G021082P04AtanH0 q11EdgeS000G021082P04AtanH1_exact hBridge33
theorem q11EdgeS000G021082P04AtanP0_exact : (q11EdgeS000G021082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G021082P04AtanP0 := by
  have hBridge1 : q11EdgeS000G021082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G021082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_990968c256fea6a8 : q11EdgeS000G021082P04AtanP1 = N3.frac (39290185153466592409) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G021082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P04AtanP1_exact : (q11EdgeS000G021082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G021082P04AtanP1 := by
  have hBridge1 : q11EdgeS000G021082P04AtanP1 = N3.frac (39290185153466592409) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_990968c256fea6a8
  have hBridge2 : q11EdgeS000G021082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G021082P04AtanDown = N3.frac (6268188347) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6268188347 : Int) * (6268188347 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (39290185153466592409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G021082P04AtanDown * q11EdgeS000G021082P04AtanDown) = N3.frac (39290185153466592409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P04AtanDown ^ 2) = (q11EdgeS000G021082P04AtanDown * q11EdgeS000G021082P04AtanDown) := pow_two q11EdgeS000G021082P04AtanDown
  have hBridge10 : (q11EdgeS000G021082P04AtanDown ^ 2) = N3.frac (39290185153466592409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (39290185153466592409 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (39290185153466592409 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082P04AtanP0 * (q11EdgeS000G021082P04AtanDown ^ 2)) = N3.frac (39290185153466592409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39290185153466592409 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (39290185153466592409 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082P04AtanP0 * (q11EdgeS000G021082P04AtanDown ^ 2)) = q11EdgeS000G021082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P04AtanDown ^ 2) 0 q11EdgeS000G021082P04AtanP0 q11EdgeS000G021082P04AtanP1 q11EdgeS000G021082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6d8a2d0dd2c6271c : q11EdgeS000G021082P04AtanP2 = N3.frac (1543718649393686637690406315630136423281) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G021082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P04AtanP2_exact : (q11EdgeS000G021082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G021082P04AtanP2 := by
  have hBridge1 : q11EdgeS000G021082P04AtanP2 = N3.frac (1543718649393686637690406315630136423281) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_6d8a2d0dd2c6271c
  have hBridge2 : q11EdgeS000G021082P04AtanP1 = N3.frac (39290185153466592409) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_990968c256fea6a8
  have hBridge3 : q11EdgeS000G021082P04AtanDown = N3.frac (6268188347) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6268188347 : Int) * (6268188347 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (39290185153466592409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G021082P04AtanDown * q11EdgeS000G021082P04AtanDown) = N3.frac (39290185153466592409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P04AtanDown ^ 2) = (q11EdgeS000G021082P04AtanDown * q11EdgeS000G021082P04AtanDown) := pow_two q11EdgeS000G021082P04AtanDown
  have hBridge10 : (q11EdgeS000G021082P04AtanDown ^ 2) = N3.frac (39290185153466592409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (39290185153466592409 : Int) * (39290185153466592409 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (1543718649393686637690406315630136423281 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082P04AtanP1 * (q11EdgeS000G021082P04AtanDown ^ 2)) = N3.frac (1543718649393686637690406315630136423281) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1543718649393686637690406315630136423281 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (1543718649393686637690406315630136423281 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082P04AtanP1 * (q11EdgeS000G021082P04AtanDown ^ 2)) = q11EdgeS000G021082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P04AtanDown ^ 2) 1 q11EdgeS000G021082P04AtanP1 q11EdgeS000G021082P04AtanP2 q11EdgeS000G021082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_dbe08e247d0b47b5 : q11EdgeS000G021082P04AtanP3 = N3.frac (60652991559537326587556919070579694816358349453730325473929) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G021082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P04AtanP3_exact : (q11EdgeS000G021082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G021082P04AtanP3 := by
  have hBridge1 : q11EdgeS000G021082P04AtanP3 = N3.frac (60652991559537326587556919070579694816358349453730325473929) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_dbe08e247d0b47b5
  have hBridge2 : q11EdgeS000G021082P04AtanP2 = N3.frac (1543718649393686637690406315630136423281) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_6d8a2d0dd2c6271c
  have hBridge3 : q11EdgeS000G021082P04AtanDown = N3.frac (6268188347) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6268188347 : Int) * (6268188347 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (39290185153466592409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G021082P04AtanDown * q11EdgeS000G021082P04AtanDown) = N3.frac (39290185153466592409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P04AtanDown ^ 2) = (q11EdgeS000G021082P04AtanDown * q11EdgeS000G021082P04AtanDown) := pow_two q11EdgeS000G021082P04AtanDown
  have hBridge10 : (q11EdgeS000G021082P04AtanDown ^ 2) = N3.frac (39290185153466592409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1543718649393686637690406315630136423281 : Int) * (39290185153466592409 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (60652991559537326587556919070579694816358349453730325473929 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082P04AtanP2 * (q11EdgeS000G021082P04AtanDown ^ 2)) = N3.frac (60652991559537326587556919070579694816358349453730325473929) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (60652991559537326587556919070579694816358349453730325473929 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (60652991559537326587556919070579694816358349453730325473929 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082P04AtanP2 * (q11EdgeS000G021082P04AtanDown ^ 2)) = q11EdgeS000G021082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P04AtanDown ^ 2) 2 q11EdgeS000G021082P04AtanP2 q11EdgeS000G021082P04AtanP3 q11EdgeS000G021082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7f63035b705a94b9 : q11EdgeS000G021082P04AtanP4 = N3.frac (2383067268485868010084562204347220816670713704065390349280502750975371598804961) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G021082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P04AtanP4_exact : (q11EdgeS000G021082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G021082P04AtanP4 := by
  have hBridge1 : q11EdgeS000G021082P04AtanP4 = N3.frac (2383067268485868010084562204347220816670713704065390349280502750975371598804961) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7f63035b705a94b9
  have hBridge2 : q11EdgeS000G021082P04AtanP3 = N3.frac (60652991559537326587556919070579694816358349453730325473929) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_dbe08e247d0b47b5
  have hBridge3 : q11EdgeS000G021082P04AtanDown = N3.frac (6268188347) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6268188347 : Int) * (6268188347 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (39290185153466592409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G021082P04AtanDown * q11EdgeS000G021082P04AtanDown) = N3.frac (39290185153466592409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P04AtanDown ^ 2) = (q11EdgeS000G021082P04AtanDown * q11EdgeS000G021082P04AtanDown) := pow_two q11EdgeS000G021082P04AtanDown
  have hBridge10 : (q11EdgeS000G021082P04AtanDown ^ 2) = N3.frac (39290185153466592409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (60652991559537326587556919070579694816358349453730325473929 : Int) * (39290185153466592409 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (2383067268485868010084562204347220816670713704065390349280502750975371598804961 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082P04AtanP3 * (q11EdgeS000G021082P04AtanDown ^ 2)) = N3.frac (2383067268485868010084562204347220816670713704065390349280502750975371598804961) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2383067268485868010084562204347220816670713704065390349280502750975371598804961 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (2383067268485868010084562204347220816670713704065390349280502750975371598804961 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082P04AtanP3 * (q11EdgeS000G021082P04AtanDown ^ 2)) = q11EdgeS000G021082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P04AtanDown ^ 2) 3 q11EdgeS000G021082P04AtanP3 q11EdgeS000G021082P04AtanP4 q11EdgeS000G021082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1e10cf7f80182d54 : q11EdgeS000G021082P04AtanP5 = N3.frac (93631154211975637177753991133029519560604930498688971309379476995344342655333276958900621274141049) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G021082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P04AtanP5_exact : (q11EdgeS000G021082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G021082P04AtanP5 := by
  have hBridge1 : q11EdgeS000G021082P04AtanP5 = N3.frac (93631154211975637177753991133029519560604930498688971309379476995344342655333276958900621274141049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_1e10cf7f80182d54
  have hBridge2 : q11EdgeS000G021082P04AtanP4 = N3.frac (2383067268485868010084562204347220816670713704065390349280502750975371598804961) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7f63035b705a94b9
  have hBridge3 : q11EdgeS000G021082P04AtanDown = N3.frac (6268188347) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6268188347 : Int) * (6268188347 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (39290185153466592409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G021082P04AtanDown * q11EdgeS000G021082P04AtanDown) = N3.frac (39290185153466592409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P04AtanDown ^ 2) = (q11EdgeS000G021082P04AtanDown * q11EdgeS000G021082P04AtanDown) := pow_two q11EdgeS000G021082P04AtanDown
  have hBridge10 : (q11EdgeS000G021082P04AtanDown ^ 2) = N3.frac (39290185153466592409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2383067268485868010084562204347220816670713704065390349280502750975371598804961 : Int) * (39290185153466592409 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (93631154211975637177753991133029519560604930498688971309379476995344342655333276958900621274141049 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082P04AtanP4 * (q11EdgeS000G021082P04AtanDown ^ 2)) = N3.frac (93631154211975637177753991133029519560604930498688971309379476995344342655333276958900621274141049) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (93631154211975637177753991133029519560604930498688971309379476995344342655333276958900621274141049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (93631154211975637177753991133029519560604930498688971309379476995344342655333276958900621274141049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082P04AtanP4 * (q11EdgeS000G021082P04AtanDown ^ 2)) = q11EdgeS000G021082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P04AtanDown ^ 2) 4 q11EdgeS000G021082P04AtanP4 q11EdgeS000G021082P04AtanP5 q11EdgeS000G021082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a83463ac6d974c22 : q11EdgeS000G021082P04AtanP6 = N3.frac (3678785385121306180440320893501528273282927806978081582523285355150358596385537913261507591581850221119543618458697041) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G021082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P04AtanP6_exact : (q11EdgeS000G021082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G021082P04AtanP6 := by
  have hBridge1 : q11EdgeS000G021082P04AtanP6 = N3.frac (3678785385121306180440320893501528273282927806978081582523285355150358596385537913261507591581850221119543618458697041) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_a83463ac6d974c22
  have hBridge2 : q11EdgeS000G021082P04AtanP5 = N3.frac (93631154211975637177753991133029519560604930498688971309379476995344342655333276958900621274141049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_1e10cf7f80182d54
  have hBridge3 : q11EdgeS000G021082P04AtanDown = N3.frac (6268188347) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6268188347 : Int) * (6268188347 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (39290185153466592409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G021082P04AtanDown * q11EdgeS000G021082P04AtanDown) = N3.frac (39290185153466592409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P04AtanDown ^ 2) = (q11EdgeS000G021082P04AtanDown * q11EdgeS000G021082P04AtanDown) := pow_two q11EdgeS000G021082P04AtanDown
  have hBridge10 : (q11EdgeS000G021082P04AtanDown ^ 2) = N3.frac (39290185153466592409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (93631154211975637177753991133029519560604930498688971309379476995344342655333276958900621274141049 : Int) * (39290185153466592409 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (3678785385121306180440320893501528273282927806978081582523285355150358596385537913261507591581850221119543618458697041 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082P04AtanP5 * (q11EdgeS000G021082P04AtanDown ^ 2)) = N3.frac (3678785385121306180440320893501528273282927806978081582523285355150358596385537913261507591581850221119543618458697041) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3678785385121306180440320893501528273282927806978081582523285355150358596385537913261507591581850221119543618458697041 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (3678785385121306180440320893501528273282927806978081582523285355150358596385537913261507591581850221119543618458697041 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082P04AtanP5 * (q11EdgeS000G021082P04AtanDown ^ 2)) = q11EdgeS000G021082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P04AtanDown ^ 2) 5 q11EdgeS000G021082P04AtanP5 q11EdgeS000G021082P04AtanP6 q11EdgeS000G021082P04AtanP5_exact hBridge19
def q11EdgeS000G021082P04AtanSeries : QI := ⟨((52528063548979122984402915261247364853921707510530066785196708441732065451593974486233246525858216855407200286501812256634780158588892102354169276996093 : Rat) / (45045 * 2 ^ 494)), ((52528063551074511806060035539271369233776747856889849660411495672386601891489571165656412123970900789804816071424616659672408611089964795627142994388483 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS000G021082P04AtanShifted : QI := ⟨((52528063548979122984402915261247364853921707510530066785196708441732065451593974486233246525858216855407200286501812256634780158588892102354169276996093 : Rat) / (45045 * 2 ^ 494)), ((52528063551074511806060035539271369233776747856889849660411495672386601891489571165656412123970900789804816071424616659672408611089964795627142994388483 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS000G021082P04AtanPositive : QI := ⟨((68024377142589152021450353862089102547863905512237046718779649598507114953038598290528073638994913060760277519049452387655752302255500318751007487817194023559942602313 : Rat) / (859165191650390625 * 2 ^ 494)), ((68024377142629118391712054342507589391266423317227762139941223600886871999548785822792823145878073711021033510025297618947021567189771406803554845650180139269019697591 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS000G021082P04AtanValue : QI := ⟨((425510104347 : Rat) / 274877906944), ((851020208695 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_a20abf6703d0b0d0 : q11EdgeS000G021082P04AtanSeries.lo = N3.frac (52528063548979122984402915261247364853921707510530066785196708441732065451593974486233246525858216855407200286501812256634780158588892102354169276996093) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G021082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_40840398fb6f407d : q11EdgeS000G021082P04AtanSeries.hi = N3.frac (52528063551074511806060035539271369233776747856889849660411495672386601891489571165656412123970900789804816071424616659672408611089964795627142994388483) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G021082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P04AtanSeries_exact : atser q11EdgeS000G021082P04AtanRatio = q11EdgeS000G021082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G021082P04AtanRatio q11EdgeS000G021082P04AtanDown q11EdgeS000G021082P04AtanUp q11EdgeS000G021082P04AtanH0 q11EdgeS000G021082P04AtanP6 q11EdgeS000G021082P04AtanSeries
    q11EdgeS000G021082P04AtanDown_exact q11EdgeS000G021082P04AtanUp_exact q11EdgeS000G021082P04AtanH0_exact q11EdgeS000G021082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082P04AtanDown = N3.frac (6268188347) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G021082P04AtanUp = N3.frac (25072753389) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G021082P04AtanH0 = N3.frac (8531518371780013830381825647420338563681757368946134133102437794982890803077998157860282519274079807824587746393309213) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_906dc4b5c1f87181
  have hBridge7 : q11EdgeS000G021082P04AtanP6 = N3.frac (3678785385121306180440320893501528273282927806978081582523285355150358596385537913261507591581850221119543618458697041) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_a83463ac6d974c22
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (6268188347 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6268188347 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G021082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (6268188347 : Int) * (8531518371780013830381825647420338563681757368946134133102437794982890803077998157860282519274079807824587746393309213 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (53477164040207896339098194083745896795664708956509537643811647543804131196226979785187289341441589950554080332021532087694340911 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G021082P04AtanDown * q11EdgeS000G021082P04AtanH0) = N3.frac (53477164040207896339098194083745896795664708956509537643811647543804131196226979785187289341441589950554080332021532087694340911) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6268188347 : Int) * (3678785385121306180440320893501528273282927806978081582523285355150358596385537913261507591581850221119543618458697041 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (23059319682131278581655098753586907549283079513742276259987776119309234186735105067232478649205388852720896603181018893199581227 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G021082P04AtanDown * q11EdgeS000G021082P04AtanP6) = N3.frac (23059319682131278581655098753586907549283079513742276259987776119309234186735105067232478649205388852720896603181018893199581227) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (23059319682131278581655098753586907549283079513742276259987776119309234186735105067232478649205388852720896603181018893199581227 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (23059319682131278581655098753586907549283079513742276259987776119309234186735105067232478649205388852720896603181018893199581227 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G021082P04AtanDown * q11EdgeS000G021082P04AtanP6) / (13 : Rat)) = N3.frac (23059319682131278581655098753586907549283079513742276259987776119309234186735105067232478649205388852720896603181018893199581227) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((53477164040207896339098194083745896795664708956509537643811647543804131196226979785187289341441589950554080332021532087694340911 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (23059319682131278581655098753586907549283079513742276259987776119309234186735105067232478649205388852720896603181018893199581227 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (52528063548979122984402915261247364853921707510530066785196708441732065451593974486233246525858216855407200286501812256634780158588892102354169276996093 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G021082P04AtanDown * q11EdgeS000G021082P04AtanH0) - ((q11EdgeS000G021082P04AtanDown * q11EdgeS000G021082P04AtanP6) / (13 : Rat))) = N3.frac (52528063548979122984402915261247364853921707510530066785196708441732065451593974486233246525858216855407200286501812256634780158588892102354169276996093) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((53477164040207896339098194083745896795664708956509537643811647543804131196226979785187289341441589950554080332021532087694340911 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (23059319682131278581655098753586907549283079513742276259987776119309234186735105067232478649205388852720896603181018893199581227 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (52528063548979122984562716346644534614492577344892424054513240182762299426075689774740059518772291133523121363540805601384135972048936563284042374899203 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G021082P04AtanDown * q11EdgeS000G021082P04AtanH0) + ((q11EdgeS000G021082P04AtanDown * q11EdgeS000G021082P04AtanP6) / (13 : Rat))) = N3.frac (52528063548979122984562716346644534614492577344892424054513240182762299426075689774740059518772291133523121363540805601384135972048936563284042374899203) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((25072753389 : Int) * 274877906944 - (6268188347 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G021082P04AtanUp - q11EdgeS000G021082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((52528063548979122984562716346644534614492577344892424054513240182762299426075689774740059518772291133523121363540805601384135972048936563284042374899203 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (52528063551074511806060035539271369233776747856889849660411495672386601891489571165656412123970900789804816071424616659672408611089964795627142994388483 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G021082P04AtanDown * q11EdgeS000G021082P04AtanH0) + ((q11EdgeS000G021082P04AtanDown * q11EdgeS000G021082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G021082P04AtanUp - q11EdgeS000G021082P04AtanDown)) = N3.frac (52528063551074511806060035539271369233776747856889849660411495672386601891489571165656412123970900789804816071424616659672408611089964795627142994388483) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G021082P04AtanSeries.lo = N3.frac (52528063548979122984402915261247364853921707510530066785196708441732065451593974486233246525858216855407200286501812256634780158588892102354169276996093) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a20abf6703d0b0d0
  have hBridge52 : q11EdgeS000G021082P04AtanSeries.hi = N3.frac (52528063551074511806060035539271369233776747856889849660411495672386601891489571165656412123970900789804816071424616659672408611089964795627142994388483) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_40840398fb6f407d
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (52528063548979122984402915261247364853921707510530066785196708441732065451593974486233246525858216855407200286501812256634780158588892102354169276996093 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (52528063548979122984402915261247364853921707510530066785196708441732065451593974486233246525858216855407200286501812256634780158588892102354169276996093 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G021082P04AtanDown * q11EdgeS000G021082P04AtanH0) - ((q11EdgeS000G021082P04AtanDown * q11EdgeS000G021082P04AtanP6) / (13 : Rat))) = q11EdgeS000G021082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (52528063551074511806060035539271369233776747856889849660411495672386601891489571165656412123970900789804816071424616659672408611089964795627142994388483 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (52528063551074511806060035539271369233776747856889849660411495672386601891489571165656412123970900789804816071424616659672408611089964795627142994388483 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G021082P04AtanDown * q11EdgeS000G021082P04AtanH0) + ((q11EdgeS000G021082P04AtanDown * q11EdgeS000G021082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G021082P04AtanUp - q11EdgeS000G021082P04AtanDown)) = q11EdgeS000G021082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_411cbfad9c8cb4f2 : q11EdgeS000G021082P04AtanShifted.lo = N3.frac (52528063548979122984402915261247364853921707510530066785196708441732065451593974486233246525858216855407200286501812256634780158588892102354169276996093) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G021082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1d19b6298308c690 : q11EdgeS000G021082P04AtanShifted.hi = N3.frac (52528063551074511806060035539271369233776747856889849660411495672386601891489571165656412123970900789804816071424616659672408611089964795627142994388483) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G021082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P04AtanShifted_exact : atanS q11EdgeS000G021082P04AtanReduced = q11EdgeS000G021082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G021082P04AtanReduced q11EdgeS000G021082P04AtanRatio q11EdgeS000G021082P04AtanIndex q11EdgeS000G021082P04AtanSeries q11EdgeS000G021082P04AtanShifted
    q11EdgeS000G021082P04AtanIndex_exact q11EdgeS000G021082P04AtanRatio_exact q11EdgeS000G021082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082P04AtanSeries.lo = N3.frac (52528063548979122984402915261247364853921707510530066785196708441732065451593974486233246525858216855407200286501812256634780158588892102354169276996093) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a20abf6703d0b0d0
  have hBridge5 : q11EdgeS000G021082P04AtanSeries.hi = N3.frac (52528063551074511806060035539271369233776747856889849660411495672386601891489571165656412123970900789804816071424616659672408611089964795627142994388483) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_40840398fb6f407d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (52528063548979122984402915261247364853921707510530066785196708441732065451593974486233246525858216855407200286501812256634780158588892102354169276996093 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (52528063548979122984402915261247364853921707510530066785196708441732065451593974486233246525858216855407200286501812256634780158588892102354169276996093 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G021082P04AtanSeries.lo) = N3.frac (52528063548979122984402915261247364853921707510530066785196708441732065451593974486233246525858216855407200286501812256634780158588892102354169276996093) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (52528063551074511806060035539271369233776747856889849660411495672386601891489571165656412123970900789804816071424616659672408611089964795627142994388483 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (52528063551074511806060035539271369233776747856889849660411495672386601891489571165656412123970900789804816071424616659672408611089964795627142994388483 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G021082P04AtanSeries.hi) = N3.frac (52528063551074511806060035539271369233776747856889849660411495672386601891489571165656412123970900789804816071424616659672408611089964795627142994388483) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G021082P04AtanShifted.lo = N3.frac (52528063548979122984402915261247364853921707510530066785196708441732065451593974486233246525858216855407200286501812256634780158588892102354169276996093) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_411cbfad9c8cb4f2
  have hBridge17 : q11EdgeS000G021082P04AtanShifted.hi = N3.frac (52528063551074511806060035539271369233776747856889849660411495672386601891489571165656412123970900789804816071424616659672408611089964795627142994388483) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1d19b6298308c690
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (52528063548979122984402915261247364853921707510530066785196708441732065451593974486233246525858216855407200286501812256634780158588892102354169276996093 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (52528063548979122984402915261247364853921707510530066785196708441732065451593974486233246525858216855407200286501812256634780158588892102354169276996093 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G021082P04AtanSeries.lo) = q11EdgeS000G021082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (52528063551074511806060035539271369233776747856889849660411495672386601891489571165656412123970900789804816071424616659672408611089964795627142994388483 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (52528063551074511806060035539271369233776747856889849660411495672386601891489571165656412123970900789804816071424616659672408611089964795627142994388483 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G021082P04AtanSeries.hi) = q11EdgeS000G021082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G021082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a88c154d745f9934 : q11EdgeS000G021082P04AtanPositive.lo = N3.frac (68024377142589152021450353862089102547863905512237046718779649598507114953038598290528073638994913060760277519049452387655752302255500318751007487817194023559942602313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G021082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b5e1c6d67c09f1af : q11EdgeS000G021082P04AtanPositive.hi = N3.frac (68024377142629118391712054342507589391266423317227762139941223600886871999548785822792823145878073711021033510025297618947021567189771406803554845650180139269019697591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G021082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P04AtanPositive_exact : atanP q11EdgeS000G021082P04AtanMagnitude = q11EdgeS000G021082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G021082P04AtanMagnitude q11EdgeS000G021082P04AtanReduced q11EdgeS000G021082P04AtanShifted q11EdgeS000G021082P04AtanPositive
    q11EdgeS000G021082P04AtanReduced_exact q11EdgeS000G021082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082P04AtanMagnitude = N3.frac (517548488887466394691) (11801935787500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11801935787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11801935787499999999 rfl
  have hInt7 : (1 : Int) * 11801935787500000000 < (517548488887466394691 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 505746553099966394690 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G021082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G021082P04AtanShifted.lo = N3.frac (52528063548979122984402915261247364853921707510530066785196708441732065451593974486233246525858216855407200286501812256634780158588892102354169276996093) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_411cbfad9c8cb4f2
  have hBridge24 : q11EdgeS000G021082P04AtanShifted.hi = N3.frac (52528063551074511806060035539271369233776747856889849660411495672386601891489571165656412123970900789804816071424616659672408611089964795627142994388483) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1d19b6298308c690
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (52528063551074511806060035539271369233776747856889849660411495672386601891489571165656412123970900789804816071424616659672408611089964795627142994388483 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (68024377142589152021450353862089102547863905512237046718779649598507114953038598290528073638994913060760277519049452387655752302255500318751007487817194023559942602313 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G021082P04AtanShifted.hi) = N3.frac (68024377142589152021450353862089102547863905512237046718779649598507114953038598290528073638994913060760277519049452387655752302255500318751007487817194023559942602313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (52528063548979122984402915261247364853921707510530066785196708441732065451593974486233246525858216855407200286501812256634780158588892102354169276996093 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (68024377142629118391712054342507589391266423317227762139941223600886871999548785822792823145878073711021033510025297618947021567189771406803554845650180139269019697591 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G021082P04AtanShifted.lo) = N3.frac (68024377142629118391712054342507589391266423317227762139941223600886871999548785822792823145878073711021033510025297618947021567189771406803554845650180139269019697591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G021082P04AtanPositive.lo = N3.frac (68024377142589152021450353862089102547863905512237046718779649598507114953038598290528073638994913060760277519049452387655752302255500318751007487817194023559942602313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a88c154d745f9934
  have hBridge46 : q11EdgeS000G021082P04AtanPositive.hi = N3.frac (68024377142629118391712054342507589391266423317227762139941223600886871999548785822792823145878073711021033510025297618947021567189771406803554845650180139269019697591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b5e1c6d67c09f1af
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (68024377142589152021450353862089102547863905512237046718779649598507114953038598290528073638994913060760277519049452387655752302255500318751007487817194023559942602313 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (68024377142589152021450353862089102547863905512237046718779649598507114953038598290528073638994913060760277519049452387655752302255500318751007487817194023559942602313 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G021082P04AtanShifted.hi) = q11EdgeS000G021082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (68024377142629118391712054342507589391266423317227762139941223600886871999548785822792823145878073711021033510025297618947021567189771406803554845650180139269019697591 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (68024377142629118391712054342507589391266423317227762139941223600886871999548785822792823145878073711021033510025297618947021567189771406803554845650180139269019697591 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G021082P04AtanShifted.lo) = q11EdgeS000G021082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G021082P04AtanValue_exact : atanI q11EdgeS000G021082P04AtanArgument = q11EdgeS000G021082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G021082P04AtanArgument q11EdgeS000G021082P04AtanMagnitude q11EdgeS000G021082P04AtanPositive q11EdgeS000G021082P04AtanValue
    q11EdgeS000G021082P04AtanMagnitude_exact q11EdgeS000G021082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082P04AtanArgument = N3.frac (517548488887466394691) (11801935787500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11801935787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11801935787499999999 rfl
  have hInt7 : (0 : Int) * 11801935787500000000 ≤ (517548488887466394691 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 517548488887466394691 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G021082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G021082P04AtanPositive.lo = N3.frac (68024377142589152021450353862089102547863905512237046718779649598507114953038598290528073638994913060760277519049452387655752302255500318751007487817194023559942602313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a88c154d745f9934
  have hBridge10 : q11EdgeS000G021082P04AtanPositive.hi = N3.frac (68024377142629118391712054342507589391266423317227762139941223600886871999548785822792823145878073711021033510025297618947021567189771406803554845650180139269019697591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b5e1c6d67c09f1af
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1702040417388 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (68024377142589152021450353862089102547863905512237046718779649598507114953038598290528073638994913060760277519049452387655752302255500318751007487817194023559942602313 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 40507492491865254086982765431744143827730050073900798785559444806178588225500803270518949427248997516199748446326875394940191251991317146122836192411384978296052645888 rfl
  have hInt13 : (68024377142589152021450353862089102547863905512237046718779649598507114953038598290528073638994913060760277519049452387655752302255500318751007487817194023559942602313 : Int) * 1099511627776 < ((1702040417388 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3435996085942205307574749323266223748034200968706584180206406833297933641729303716455796951655688684079752838786800020161513143156664357508989113188615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS000G021082P04AtanPositive.lo) = N3.frac (1702040417388) 1099511627776 := root129_rdn_cert (1702040417388 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1702040417390 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (68024377142629118391712054342507589391266423317227762139941223600886871999548785822792823145878073711021033510025297618947021567189771406803554845650180139269019697591 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 40507492736798409027116933549076134394129848319441043878643561086524500125705946381541485860258769806115804115723879844837888529554306876765518916906226466087675887615 rfl
  have hInt17 : (68024377142629118391712054342507589391266423317227762139941223600886871999548785822792823145878073711021033510025297618947021567189771406803554845650180139269019697591 : Int) * 1099511627776 ≤ (1702040417390 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3435995841009050367440581205934233181634402723166339087122290552952021741524160605433260518645916394163697169389795570263815865593674626866306388693773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS000G021082P04AtanPositive.hi) = N3.frac (1702040417390) 1099511627776 := root129_rup_cert (1702040417390 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G021082P04AtanValue.lo = N3.frac (425510104347) (274877906944) := rfl
  have hBridge20 : q11EdgeS000G021082P04AtanValue.hi = N3.frac (851020208695) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1702040417388 : Int) * 274877906944 = (425510104347 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G021082P04AtanPositive.lo) = q11EdgeS000G021082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1702040417390 : Int) * 549755813888 = (851020208695 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G021082P04AtanPositive.hi) = q11EdgeS000G021082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G021082P04 : EV := ⟨⟨((-837803292471 : Rat) / 1099511627776), ((-837803291227 : Rat) / 1099511627776)⟩, ⟨((1109378074605 : Rat) / 2199023255552), ((1109378076107 : Rat) / 2199023255552)⟩, ⟨((425510104347 : Rat) / 274877906944), ((851020208695 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G021082P04AtU_exact : edge q11EdgeS000G021082P04U q11EdgeS000G021082Y = q11EdgeS000G021082P04 := by
  refine q11Edge082_exact q11EdgeS000G021082P04U q11EdgeS000G021082Y q11EdgeS000G021082P04LogArgument q11EdgeS000G021082P04AtanArgument q11EdgeS000G021082P04LogValue q11EdgeS000G021082P04AtanValue q11EdgeS000G021082P04
    q11EdgeS000G021082P04LogArgument_exact q11EdgeS000G021082P04AtanArgument_exact q11EdgeS000G021082P04LogValue_exact q11EdgeS000G021082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082P04U = N3.frac (517548488887466394691) (312584993459824045000) := rfl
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
  have hInt18 : (0 : Int) * 312584993459824045000 ≤ (517548488887466394691 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 517548488887466394691 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G021082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62516998691964809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62516998691964808 rfl
  have hInt22 : (0 : Int) * 62516998691964809 ≤ (2360387157500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2360387157500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G021082P04LogValue.lo = N3.frac (1109378074605) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G021082P04LogValue.hi = N3.frac (1109378076107) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1109378074605 : Int) * (2199023255552 : Int) = (1109378074605 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P04LogValue.lo) = N3.frac (1109378074605) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1109378076107 : Int) * (2199023255552 : Int) = (1109378076107 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P04LogValue.hi) = N3.frac (1109378076107) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G021082P04AtanValue.lo = N3.frac (425510104347) (274877906944) := rfl
  have hBridge37 : q11EdgeS000G021082P04AtanValue.hi = N3.frac (851020208695) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1109378074605 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1089645180947 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1089645180947) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (687381669954722899552989347840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (517548488887466394691 : Int) * (-1089645180947 : Int) * (687381669954722899552989347840000 : Int) = (-563944216822629738363456415152377 : Int) * 312584993459824045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G021082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P04LogValue.lo) - (1 : Rat))) = N3.frac (-563944216822629738363456415152377) (687381669954722899552989347840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62516998691964809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (537016929652127265275772928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2360387157500000 : Int) * (425510104347 : Int) * (537016929652127265275772928 : Int) = (31386518302723241364140625 : Int) * 62516998691964809 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS000G021082Y * q11EdgeS000G021082P04AtanValue.lo) = N3.frac (31386518302723241364140625) (537016929652127265275772928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (687381669954722899552989347840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (537016929652127265275772928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (687381669954722899552989347840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-563944216822629738363456415152377 : Int) * 537016929652127265275772928 + (31386518302723241364140625 : Int) * 687381669954722899552989347840000) * (687381669954722899552989347840000 : Int) = (-523769473395143989417356415152377 : Int) * 687381669954722899552989347840000 * 537016929652127265275772928 := rfl
  have hBridge57 : ((q11EdgeS000G021082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082P04AtanValue.lo)) = N3.frac (-523769473395143989417356415152377) (687381669954722899552989347840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1109378076107 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1089645179445 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1089645179445) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (137476333990944579910597869568000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (517548488887466394691 : Int) * (-1089645179445 : Int) * (137476333990944579910597869568000 : Int) = (-112788843209054381610896378065299 : Int) * 312584993459824045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G021082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P04LogValue.hi) - (1 : Rat))) = N3.frac (-112788843209054381610896378065299) (137476333990944579910597869568000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62516998691964809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1074033859304254530551545856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2360387157500000 : Int) * (851020208695 : Int) * (1074033859304254530551545856 : Int) = (62773036605520244826953125 : Int) * 62516998691964809 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G021082Y * q11EdgeS000G021082P04AtanValue.hi) = N3.frac (62773036605520244826953125) (1074033859304254530551545856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (137476333990944579910597869568000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1074033859304254530551545856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (137476333990944579910597869568000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-112788843209054381610896378065299 : Int) * 1074033859304254530551545856 + (62773036605520244826953125 : Int) * 137476333990944579910597869568000) * (137476333990944579910597869568000 : Int) = (-104753894523547790273046378065299 : Int) * 137476333990944579910597869568000 * 1074033859304254530551545856 := rfl
  have hBridge77 : ((q11EdgeS000G021082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082P04AtanValue.hi)) = N3.frac (-104753894523547790273046378065299) (137476333990944579910597869568000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (687381669954722899552989347840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-837803292471 : Int) * 687381669954722899552989347840000 ≤ (-523769473395143989417356415152377 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 208009683774219899797005767016448 rfl
  have hInt80 : (-523769473395143989417356415152377 : Int) * 1099511627776 < ((-837803292471 : Int)+1) * 687381669954722899552989347840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 479371986180502999755983580823551 rfl
  have hBridge81 : (rdn ((q11EdgeS000G021082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082P04AtanValue.lo))) = N3.frac (-837803292471) 1099511627776 := root129_rdn_cert (-837803292471 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (137476333990944579910597869568000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-837803291227 : Int)-1) * 137476333990944579910597869568000 < (-104753894523547790273046378065299 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111694552001662476357457439358975 rfl
  have hInt84 : (-104753894523547790273046378065299 : Int) * 1099511627776 ≤ (-837803291227 : Int) * 137476333990944579910597869568000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25781781989282103553140430209024 rfl
  have hBridge85 : (rup ((q11EdgeS000G021082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082P04AtanValue.hi))) = N3.frac (-837803291227) 1099511627776 := root129_rup_cert (-837803291227 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G021082P04.g.lo = N3.frac (-837803292471) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-837803292471 : Int) * 1099511627776 = (-837803292471 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G021082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082P04AtanValue.lo))) = q11EdgeS000G021082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G021082P04.g.hi = N3.frac (-837803291227) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-837803291227 : Int) * 1099511627776 = (-837803291227 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G021082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082P04AtanValue.hi))) = q11EdgeS000G021082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G021082P04.l.lo = N3.frac (1109378074605) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1109378074605 : Int) * 2199023255552 = (1109378074605 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P04LogValue.lo) = q11EdgeS000G021082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G021082P04.l.hi = N3.frac (1109378076107) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1109378076107 : Int) * 2199023255552 = (1109378076107 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P04LogValue.hi) = q11EdgeS000G021082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G021082P04.a.lo = N3.frac (425510104347) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (425510104347 : Int) * 274877906944 = (425510104347 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS000G021082P04AtanValue.lo = q11EdgeS000G021082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G021082P04.a.hi = N3.frac (851020208695) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (851020208695 : Int) * 549755813888 = (851020208695 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G021082P04AtanValue.hi = q11EdgeS000G021082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G021082P04_exact : edge (q11EdgeS000G021082X - pinnedEdge 4) q11EdgeS000G021082Y = q11EdgeS000G021082P04 := by
  rw [q11EdgeS000G021082P04U_exact]
  exact q11EdgeS000G021082P04AtU_exact

end Li2Lean.P0.Q11Data
end
