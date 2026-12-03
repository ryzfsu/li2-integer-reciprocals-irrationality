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
def q11EdgeS000G021082P02U : Rat := ((595694737252422405941 : Rat) / 312584993459824045000)
def q11EdgeS000G021082P02LogArgument : Rat := ((354991505678564839748735786055042992095481 : Rat) / 97709378136278240986551522360162025000000)
def q11EdgeS000G021082P02AtanArgument : Rat := ((595694737252422405941 : Rat) / 11801935787500000000)
theorem q11EdgeS000G021082P02U_exact : q11EdgeS000G021082X - pinnedEdge 2 = q11EdgeS000G021082P02U := by
  have hBridge1 : q11EdgeS000G021082X = N3.frac (751987233982334428441) (312584993459824045000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751987233982334428441 : Int) * 32 - (16 : Int) * 312584993459824045000) * (312584993459824045000 : Int) = (595694737252422405941 : Int) * 312584993459824045000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G021082X - pinnedEdge 2) = N3.frac (595694737252422405941) (312584993459824045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G021082P02U = N3.frac (595694737252422405941) (312584993459824045000) := rfl
  have hInt9 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (595694737252422405941 : Int) * 312584993459824045000 = (595694737252422405941 : Int) * 312584993459824045000 := rfl
  have hBridge12 : (q11EdgeS000G021082X - pinnedEdge 2) = q11EdgeS000G021082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G021082P02LogArgument_exact : q11EdgeS000G021082P02U ^ 2 + q11EdgeS000G021082Y ^ 2 = q11EdgeS000G021082P02LogArgument := by
  have hBridge1 : q11EdgeS000G021082P02U = N3.frac (595694737252422405941) (312584993459824045000) := rfl
  have hInt2 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97709378136278240986551522360162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (595694737252422405941 : Int) * (595694737252422405941 : Int) * (97709378136278240986551522360162025000000 : Int) = (354852219990232566503579536055042992095481 : Int) * 312584993459824045000 * 312584993459824045000 := rfl
  have hBridge6 : (q11EdgeS000G021082P02U * q11EdgeS000G021082P02U) = N3.frac (354852219990232566503579536055042992095481) (97709378136278240986551522360162025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P02U ^ 2) = (q11EdgeS000G021082P02U * q11EdgeS000G021082P02U) := pow_two q11EdgeS000G021082P02U
  have hBridge8 : (q11EdgeS000G021082P02U ^ 2) = N3.frac (354852219990232566503579536055042992095481) (97709378136278240986551522360162025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((354852219990232566503579536055042992095481 : Int) * 3908375125451129639462060894406481 + (5571427533290929806250000000000 : Int) * 97709378136278240986551522360162025000000) * (97709378136278240986551522360162025000000 : Int) = (354991505678564839748735786055042992095481 : Int) * 97709378136278240986551522360162025000000 * 3908375125451129639462060894406481 := rfl
  have hBridge21 : ((q11EdgeS000G021082P02U ^ 2) + (q11EdgeS000G021082Y ^ 2)) = N3.frac (354991505678564839748735786055042992095481) (97709378136278240986551522360162025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G021082P02LogArgument = N3.frac (354991505678564839748735786055042992095481) (97709378136278240986551522360162025000000) := rfl
  have hInt23 : (97709378136278240986551522360162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97709378136278240986551522360162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (354991505678564839748735786055042992095481 : Int) * 97709378136278240986551522360162025000000 = (354991505678564839748735786055042992095481 : Int) * 97709378136278240986551522360162025000000 := rfl
  have hBridge26 : ((q11EdgeS000G021082P02U ^ 2) + (q11EdgeS000G021082Y ^ 2)) = q11EdgeS000G021082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G021082P02AtanArgument_exact : q11EdgeS000G021082P02U / q11EdgeS000G021082Y = q11EdgeS000G021082P02AtanArgument := by
  have hBridge1 : q11EdgeS000G021082P02U = N3.frac (595694737252422405941) (312584993459824045000) := rfl
  have hBridge2 : q11EdgeS000G021082Y = N3.frac (2360387157500000) (62516998691964809) := rfl
  have hInt3 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62516998691964809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11801935787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2360387157500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (595694737252422405941 : Int) * 62516998691964809 * (11801935787500000000 : Int) = (595694737252422405941 : Int) * 312584993459824045000 * (2360387157500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G021082P02U / q11EdgeS000G021082Y) = N3.frac (595694737252422405941) (11801935787500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G021082P02AtanArgument = N3.frac (595694737252422405941) (11801935787500000000) := rfl
  have hInt10 : (11801935787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (11801935787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (595694737252422405941 : Int) * 11801935787500000000 = (595694737252422405941 : Int) * 11801935787500000000 := rfl
  have hBridge13 : (q11EdgeS000G021082P02U / q11EdgeS000G021082Y) = q11EdgeS000G021082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G021082P02LogK : Int := 2
def q11EdgeS000G021082P02LogDown : Rat := ((15604202343 : Rat) / 17179869184)
def q11EdgeS000G021082P02LogUp : Rat := ((998668949953 : Rat) / 1099511627776)
def q11EdgeS000G021082P02LogY : Rat := ((-1575666841 : Rat) / 32784071527)
theorem q11EdgeS000G021082P02LogK_exact : logRed q11EdgeS000G021082P02LogArgument = q11EdgeS000G021082P02LogK := by
  have hBridge1 : q11EdgeS000G021082P02LogArgument = N3.frac (354991505678564839748735786055042992095481) (97709378136278240986551522360162025000000) := rfl
  have hInt2 : (97709378136278240986551522360162025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (45720066629273030056212169266233561102921 : Int) * 354991505678564839748735786055042992095481 + (-166107241720576063480325696154975584553732 : Int) * 97709378136278240986551522360162025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G021082P02LogArgument.num = (354991505678564839748735786055042992095481 : Int) ∧ q11EdgeS000G021082P02LogArgument.den = (97709378136278240986551522360162025000000 : Nat) := N3.canonical hInt2 (45720066629273030056212169266233561102921) (-166107241720576063480325696154975584553732) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 354991505678564839748735786055042992095481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (354991505678564839748735786055042992095481 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 354991505678564839748735786055042992095481 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97709378136278240986551522360162025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97709378136278240986551522360162025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97709378136278240986551522360162025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (97709378136278240986551522360162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (390837512545112963946206089440648100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (354991505678564839748735786055042992095481 : Int) * 1 * (390837512545112963946206089440648100000000 : Int) = (354991505678564839748735786055042992095481 : Int) * 97709378136278240986551522360162025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G021082P02LogArgument / pow2z (2 : Int)) = N3.frac (354991505678564839748735786055042992095481) (390837512545112963946206089440648100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (390837512545112963946206089440648100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390837512545112963946206089440648099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (354991505678564839748735786055042992095481 : Int) * 3 ≤ (4 : Int) * 390837512545112963946206089440648100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 498375533144757336538616999597463423713557 rfl
  have hBridge42 : (q11EdgeS000G021082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (390837512545112963946206089440648100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390837512545112963946206089440648099999999 rfl
  have hInt45 : (2 : Int) * 390837512545112963946206089440648100000000 ≤ (354991505678564839748735786055042992095481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 283299491945468591353795179283832776286443 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G021082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 136 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G021082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G021082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 354991505678564839748735786055042992095481 : Int) - (Nat.log2 97709378136278240986551522360162025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G021082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G021082P02LogDown_exact : rdn (q11EdgeS000G021082P02LogArgument / pow2z q11EdgeS000G021082P02LogK) = q11EdgeS000G021082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G021082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G021082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G021082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P02LogArgument = N3.frac (354991505678564839748735786055042992095481) (97709378136278240986551522360162025000000) := rfl
  have hInt10 : (97709378136278240986551522360162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (390837512545112963946206089440648100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (354991505678564839748735786055042992095481 : Int) * 1 * (390837512545112963946206089440648100000000 : Int) = (354991505678564839748735786055042992095481 : Int) * 97709378136278240986551522360162025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082P02LogArgument / pow2z q11EdgeS000G021082P02LogK) = N3.frac (354991505678564839748735786055042992095481) (390837512545112963946206089440648100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (390837512545112963946206089440648100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (998668949952 : Int) * 390837512545112963946206089440648100000000 ≤ (354991505678564839748735786055042992095481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12383650313001407642968719219924323680256 rfl
  have hInt18 : (354991505678564839748735786055042992095481 : Int) * 1099511627776 < ((998668949952 : Int)+1) * 390837512545112963946206089440648100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 378453862232111556303237370220723776319743 rfl
  have hBridge19 : (rdn (q11EdgeS000G021082P02LogArgument / pow2z q11EdgeS000G021082P02LogK)) = N3.frac (998668949952) 1099511627776 := root129_rdn_cert (998668949952 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G021082P02LogDown = N3.frac (15604202343) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (998668949952 : Int) * 17179869184 = (15604202343 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G021082P02LogArgument / pow2z q11EdgeS000G021082P02LogK)) = q11EdgeS000G021082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G021082P02LogUp_exact : rup (q11EdgeS000G021082P02LogArgument / pow2z q11EdgeS000G021082P02LogK) = q11EdgeS000G021082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G021082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G021082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G021082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P02LogArgument = N3.frac (354991505678564839748735786055042992095481) (97709378136278240986551522360162025000000) := rfl
  have hInt10 : (97709378136278240986551522360162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (390837512545112963946206089440648100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (354991505678564839748735786055042992095481 : Int) * 1 * (390837512545112963946206089440648100000000 : Int) = (354991505678564839748735786055042992095481 : Int) * 97709378136278240986551522360162025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082P02LogArgument / pow2z q11EdgeS000G021082P02LogK) = N3.frac (354991505678564839748735786055042992095481) (390837512545112963946206089440648100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (390837512545112963946206089440648100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((998668949953 : Int)-1) * 390837512545112963946206089440648100000000 < (354991505678564839748735786055042992095481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12383650313001407642968719219924323680255 rfl
  have hInt18 : (354991505678564839748735786055042992095481 : Int) * 1099511627776 ≤ (998668949953 : Int) * 390837512545112963946206089440648100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 378453862232111556303237370220723776319744 rfl
  have hBridge19 : (rup (q11EdgeS000G021082P02LogArgument / pow2z q11EdgeS000G021082P02LogK)) = N3.frac (998668949953) 1099511627776 := root129_rup_cert (998668949953 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G021082P02LogUp = N3.frac (998668949953) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (998668949953 : Int) * 1099511627776 = (998668949953 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G021082P02LogArgument / pow2z q11EdgeS000G021082P02LogK)) = q11EdgeS000G021082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G021082P02LogY_exact : logCoordinate q11EdgeS000G021082P02LogDown = q11EdgeS000G021082P02LogY := by
  have hBridge1 : q11EdgeS000G021082P02LogDown = N3.frac (15604202343) (17179869184) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((15604202343 : Int) * 1 - (1 : Int) * 17179869184) * (17179869184 : Int) = (-1575666841 : Int) * 17179869184 * 1 := rfl
  have hBridge7 : (q11EdgeS000G021082P02LogDown - (1 : Rat)) = N3.frac (-1575666841) (17179869184) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((15604202343 : Int) * 1 + (1 : Int) * 17179869184) * (17179869184 : Int) = (32784071527 : Int) * 17179869184 * 1 := rfl
  have hBridge13 : (q11EdgeS000G021082P02LogDown + (1 : Rat)) = N3.frac (32784071527) (17179869184) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (32784071527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32784071527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-1575666841 : Int) * 17179869184 * (32784071527 : Int) = (-1575666841 : Int) * 17179869184 * (32784071527 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G021082P02LogDown - (1 : Rat)) / (q11EdgeS000G021082P02LogDown + (1 : Rat))) = N3.frac (-1575666841) (32784071527) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G021082P02LogDown = ((q11EdgeS000G021082P02LogDown - (1 : Rat)) / (q11EdgeS000G021082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G021082P02LogDown = N3.frac (-1575666841) (32784071527) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G021082P02LogY = N3.frac (-1575666841) (32784071527) := rfl
  have hInt23 : (32784071527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (32784071527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-1575666841 : Int) * 32784071527 = (-1575666841 : Int) * 32784071527 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G021082P02LogDown = q11EdgeS000G021082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G021082P02LogH0 : Rat := ((710507750639922152708735506205681005206314088882432313595307138357781054262208978742648821608879517210684916 : Rat) / 709960333563745786517834925477758939483812604304197992700857550463597098076032418786367841002776386379576255)
def q11EdgeS000G021082P02LogH1 : Rat := ((220490331006108125487997736601323310035321696110897644635029169575284805848221676574981 : Rat) / 660553970837616318655544642815907309369862067657901321156539573448680156910099302978095)
def q11EdgeS000G021082P02LogH2 : Rat := ((123120336676721895988005174528408871345941630175079639201368901536 : Rat) / 614585812420131798751524739680895653098929469886343562603235377055)
def q11EdgeS000G021082P02LogH3 : Rat := ((114569175366510642022943261439957216158370575 : Rat) / 800543229630140181325881131360227219063022613)
def q11EdgeS000G021082P02LogH4 : Rat := ((11845093338706415502548 : Rat) / 106404739242857759061171)
def q11EdgeS000G021082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G021082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G021082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G021082P02LogP1 : Rat := ((2482725993826919281 : Rat) / 1074795345887452111729)
def q11EdgeS000G021082P02LogP2 : Rat := ((6163928360423864035786937563289556961 : Rat) / 1155185035541327822981069453622261499369441)
def q11EdgeS000G021082P02LogP3 : Rat := ((15303345164511270947083322601961758331556079709998665041 : Rat) / 1241587499838650098487928767032112430502887817952209217380273489)
def q11EdgeS000G021082P02LogP4 : Rat := ((37994012832437624702121979448653180374843857622219700737561895319663555521 : Rat) / 1334452466338618825566756854173550119939115288197780446780888027169050822040604652481)
def q11EdgeS000G021082P02LogP5 : Rat := ((94328723268886426172841214729809606178719392969005218610058473514413605477518809846328900401 : Rat) / 1434263300128779366702696819146987756532954756170096954951227374673933531466732159164379476773285629049649)
def q11EdgeS000G021082P02LogP6 : Rat := ((234192373224170498447343927672898220212540809185530497530525754102414090758379568129992612554772838002115531681 : Rat) / 1541539519755589958338796306792920871364858596011709049323420719330253968314669752342808076810727321156319957557704152436233121)
theorem q11EdgeS000G021082P02LogH6_exact : hsum (q11EdgeS000G021082P02LogY ^ 2) 6 0 = q11EdgeS000G021082P02LogH6 := by
  have hBridge1 : q11EdgeS000G021082P02LogY = N3.frac (-1575666841) (32784071527) := rfl
  have hInt2 : (32784071527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (32784071527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1074795345887452111729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1575666841 : Int) * (-1575666841 : Int) * (1074795345887452111729 : Int) = (2482725993826919281 : Int) * 32784071527 * 32784071527 := rfl
  have hBridge6 : (q11EdgeS000G021082P02LogY * q11EdgeS000G021082P02LogY) = N3.frac (2482725993826919281) (1074795345887452111729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P02LogY ^ 2) = (q11EdgeS000G021082P02LogY * q11EdgeS000G021082P02LogY) := pow_two q11EdgeS000G021082P02LogY
  have hBridge8 : (q11EdgeS000G021082P02LogY ^ 2) = N3.frac (2482725993826919281) (1074795345887452111729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G021082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G021082P02LogH5_exact : hsum (q11EdgeS000G021082P02LogY ^ 2) 5 1 = q11EdgeS000G021082P02LogH5 := by
  have hBridge1 : q11EdgeS000G021082P02LogY = N3.frac (-1575666841) (32784071527) := rfl
  have hInt2 : (32784071527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (32784071527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1074795345887452111729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1575666841 : Int) * (-1575666841 : Int) * (1074795345887452111729 : Int) = (2482725993826919281 : Int) * 32784071527 * 32784071527 := rfl
  have hBridge6 : (q11EdgeS000G021082P02LogY * q11EdgeS000G021082P02LogY) = N3.frac (2482725993826919281) (1074795345887452111729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P02LogY ^ 2) = (q11EdgeS000G021082P02LogY * q11EdgeS000G021082P02LogY) := pow_two q11EdgeS000G021082P02LogY
  have hBridge8 : (q11EdgeS000G021082P02LogY ^ 2) = N3.frac (2482725993826919281) (1074795345887452111729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1074795345887452111729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2482725993826919281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1074795345887452111729 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G021082P02LogY ^ 2) * q11EdgeS000G021082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G021082P02LogY ^ 2) * q11EdgeS000G021082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G021082P02LogY ^ 2) * q11EdgeS000G021082P02LogH6)) = q11EdgeS000G021082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082P02LogY ^ 2) 5 0 q11EdgeS000G021082P02LogH6 q11EdgeS000G021082P02LogH5 q11EdgeS000G021082P02LogH6_exact hBridge32
theorem q11EdgeS000G021082P02LogH4_exact : hsum (q11EdgeS000G021082P02LogY ^ 2) 4 2 = q11EdgeS000G021082P02LogH4 := by
  have hBridge1 : q11EdgeS000G021082P02LogY = N3.frac (-1575666841) (32784071527) := rfl
  have hInt2 : (32784071527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (32784071527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1074795345887452111729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1575666841 : Int) * (-1575666841 : Int) * (1074795345887452111729 : Int) = (2482725993826919281 : Int) * 32784071527 * 32784071527 := rfl
  have hBridge6 : (q11EdgeS000G021082P02LogY * q11EdgeS000G021082P02LogY) = N3.frac (2482725993826919281) (1074795345887452111729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P02LogY ^ 2) = (q11EdgeS000G021082P02LogY * q11EdgeS000G021082P02LogY) := pow_two q11EdgeS000G021082P02LogY
  have hBridge8 : (q11EdgeS000G021082P02LogY ^ 2) = N3.frac (2482725993826919281) (1074795345887452111729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P02LogH4 = N3.frac (11845093338706415502548) (106404739242857759061171) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1074795345887452111729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11822748804761973229019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2482725993826919281 : Int) * (1 : Int) * (11822748804761973229019 : Int) = (2482725993826919281 : Int) * 1074795345887452111729 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G021082P02LogY ^ 2) * q11EdgeS000G021082P02LogH5) = N3.frac (2482725993826919281) (11822748804761973229019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11822748804761973229019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (106404739242857759061171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11822748804761973229019 + (2482725993826919281 : Int) * 9) * (106404739242857759061171 : Int) = (11845093338706415502548 : Int) * 9 * 11822748804761973229019 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G021082P02LogY ^ 2) * q11EdgeS000G021082P02LogH5)) = N3.frac (11845093338706415502548) (106404739242857759061171) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (106404739242857759061171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (106404739242857759061171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11845093338706415502548 : Int) * 106404739242857759061171 = (11845093338706415502548 : Int) * 106404739242857759061171 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G021082P02LogY ^ 2) * q11EdgeS000G021082P02LogH5)) = q11EdgeS000G021082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082P02LogY ^ 2) 4 1 q11EdgeS000G021082P02LogH5 q11EdgeS000G021082P02LogH4 q11EdgeS000G021082P02LogH5_exact hBridge32
theorem q11EdgeS000G021082P02LogH3_exact : hsum (q11EdgeS000G021082P02LogY ^ 2) 3 3 = q11EdgeS000G021082P02LogH3 := by
  have hBridge1 : q11EdgeS000G021082P02LogY = N3.frac (-1575666841) (32784071527) := rfl
  have hInt2 : (32784071527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (32784071527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1074795345887452111729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1575666841 : Int) * (-1575666841 : Int) * (1074795345887452111729 : Int) = (2482725993826919281 : Int) * 32784071527 * 32784071527 := rfl
  have hBridge6 : (q11EdgeS000G021082P02LogY * q11EdgeS000G021082P02LogY) = N3.frac (2482725993826919281) (1074795345887452111729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P02LogY ^ 2) = (q11EdgeS000G021082P02LogY * q11EdgeS000G021082P02LogY) := pow_two q11EdgeS000G021082P02LogY
  have hBridge8 : (q11EdgeS000G021082P02LogY ^ 2) = N3.frac (2482725993826919281) (1074795345887452111729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P02LogH3 = N3.frac (114569175366510642022943261439957216158370575) (800543229630140181325881131360227219063022613) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082P02LogH4 = N3.frac (11845093338706415502548) (106404739242857759061171) := rfl
  have hInt19 : (1074795345887452111729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (106404739242857759061171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (114363318518591454475125875908603888437574659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2482725993826919281 : Int) * (11845093338706415502548 : Int) * (114363318518591454475125875908603888437574659 : Int) = (29408121131312506831055075907618245827988 : Int) * 1074795345887452111729 * 106404739242857759061171 := rfl
  have hBridge23 : ((q11EdgeS000G021082P02LogY ^ 2) * q11EdgeS000G021082P02LogH4) = N3.frac (29408121131312506831055075907618245827988) (114363318518591454475125875908603888437574659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (114363318518591454475125875908603888437574659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (800543229630140181325881131360227219063022613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 114363318518591454475125875908603888437574659 + (29408121131312506831055075907618245827988 : Int) * 7) * (800543229630140181325881131360227219063022613 : Int) = (114569175366510642022943261439957216158370575 : Int) * 7 * 114363318518591454475125875908603888437574659 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G021082P02LogY ^ 2) * q11EdgeS000G021082P02LogH4)) = N3.frac (114569175366510642022943261439957216158370575) (800543229630140181325881131360227219063022613) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (800543229630140181325881131360227219063022613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (800543229630140181325881131360227219063022613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (114569175366510642022943261439957216158370575 : Int) * 800543229630140181325881131360227219063022613 = (114569175366510642022943261439957216158370575 : Int) * 800543229630140181325881131360227219063022613 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G021082P02LogY ^ 2) * q11EdgeS000G021082P02LogH4)) = q11EdgeS000G021082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082P02LogY ^ 2) 3 2 q11EdgeS000G021082P02LogH4 q11EdgeS000G021082P02LogH3 q11EdgeS000G021082P02LogH4_exact hBridge32
theorem q11EdgeS000G021082P02LogH2_exact : hsum (q11EdgeS000G021082P02LogY ^ 2) 2 4 = q11EdgeS000G021082P02LogH2 := by
  have hBridge1 : q11EdgeS000G021082P02LogY = N3.frac (-1575666841) (32784071527) := rfl
  have hInt2 : (32784071527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (32784071527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1074795345887452111729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1575666841 : Int) * (-1575666841 : Int) * (1074795345887452111729 : Int) = (2482725993826919281 : Int) * 32784071527 * 32784071527 := rfl
  have hBridge6 : (q11EdgeS000G021082P02LogY * q11EdgeS000G021082P02LogY) = N3.frac (2482725993826919281) (1074795345887452111729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P02LogY ^ 2) = (q11EdgeS000G021082P02LogY * q11EdgeS000G021082P02LogY) := pow_two q11EdgeS000G021082P02LogY
  have hBridge8 : (q11EdgeS000G021082P02LogY ^ 2) = N3.frac (2482725993826919281) (1074795345887452111729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P02LogH2 = N3.frac (123120336676721895988005174528408871345941630175079639201368901536) (614585812420131798751524739680895653098929469886343562603235377055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082P02LogH3 = N3.frac (114569175366510642022943261439957216158370575) (800543229630140181325881131360227219063022613) := rfl
  have hInt19 : (1074795345887452111729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (800543229630140181325881131360227219063022613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (122917162484026359750304947936179130619785893977268712520647075411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2482725993826919281 : Int) * (114569175366510642022943261439957216158370575 : Int) * (122917162484026359750304947936179130619785893977268712520647075411 : Int) = (40634838539107247540045318445948145231147239562185336144365225 : Int) * 1074795345887452111729 * 800543229630140181325881131360227219063022613 := rfl
  have hBridge23 : ((q11EdgeS000G021082P02LogY ^ 2) * q11EdgeS000G021082P02LogH3) = N3.frac (40634838539107247540045318445948145231147239562185336144365225) (122917162484026359750304947936179130619785893977268712520647075411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (122917162484026359750304947936179130619785893977268712520647075411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (614585812420131798751524739680895653098929469886343562603235377055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 122917162484026359750304947936179130619785893977268712520647075411 + (40634838539107247540045318445948145231147239562185336144365225 : Int) * 5) * (614585812420131798751524739680895653098929469886343562603235377055 : Int) = (123120336676721895988005174528408871345941630175079639201368901536 : Int) * 5 * 122917162484026359750304947936179130619785893977268712520647075411 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G021082P02LogY ^ 2) * q11EdgeS000G021082P02LogH3)) = N3.frac (123120336676721895988005174528408871345941630175079639201368901536) (614585812420131798751524739680895653098929469886343562603235377055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (614585812420131798751524739680895653098929469886343562603235377055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (614585812420131798751524739680895653098929469886343562603235377055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (123120336676721895988005174528408871345941630175079639201368901536 : Int) * 614585812420131798751524739680895653098929469886343562603235377055 = (123120336676721895988005174528408871345941630175079639201368901536 : Int) * 614585812420131798751524739680895653098929469886343562603235377055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G021082P02LogY ^ 2) * q11EdgeS000G021082P02LogH3)) = q11EdgeS000G021082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082P02LogY ^ 2) 2 3 q11EdgeS000G021082P02LogH3 q11EdgeS000G021082P02LogH2 q11EdgeS000G021082P02LogH3_exact hBridge32
theorem q11EdgeS000G021082P02LogH1_exact : hsum (q11EdgeS000G021082P02LogY ^ 2) 1 5 = q11EdgeS000G021082P02LogH1 := by
  have hBridge1 : q11EdgeS000G021082P02LogY = N3.frac (-1575666841) (32784071527) := rfl
  have hInt2 : (32784071527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (32784071527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1074795345887452111729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1575666841 : Int) * (-1575666841 : Int) * (1074795345887452111729 : Int) = (2482725993826919281 : Int) * 32784071527 * 32784071527 := rfl
  have hBridge6 : (q11EdgeS000G021082P02LogY * q11EdgeS000G021082P02LogY) = N3.frac (2482725993826919281) (1074795345887452111729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P02LogY ^ 2) = (q11EdgeS000G021082P02LogY * q11EdgeS000G021082P02LogY) := pow_two q11EdgeS000G021082P02LogY
  have hBridge8 : (q11EdgeS000G021082P02LogY ^ 2) = N3.frac (2482725993826919281) (1074795345887452111729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P02LogH1 = N3.frac (220490331006108125487997736601323310035321696110897644635029169575284805848221676574981) (660553970837616318655544642815907309369862067657901321156539573448680156910099302978095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082P02LogH2 = N3.frac (123120336676721895988005174528408871345941630175079639201368901536) (614585812420131798751524739680895653098929469886343562603235377055) := rfl
  have hInt19 : (1074795345887452111729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (614585812420131798751524739680895653098929469886343562603235377055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (660553970837616318655544642815907309369862067657901321156539573448680156910099302978095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2482725993826919281 : Int) * (123120336676721895988005174528408871345941630175079639201368901536 : Int) * (660553970837616318655544642815907309369862067657901321156539573448680156910099302978095 : Int) = (305674060236019269482855662687540245367673558263870916182645092391420211521908915616 : Int) * 1074795345887452111729 * 614585812420131798751524739680895653098929469886343562603235377055 := rfl
  have hBridge23 : ((q11EdgeS000G021082P02LogY ^ 2) * q11EdgeS000G021082P02LogH2) = N3.frac (305674060236019269482855662687540245367673558263870916182645092391420211521908915616) (660553970837616318655544642815907309369862067657901321156539573448680156910099302978095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (660553970837616318655544642815907309369862067657901321156539573448680156910099302978095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (660553970837616318655544642815907309369862067657901321156539573448680156910099302978095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 660553970837616318655544642815907309369862067657901321156539573448680156910099302978095 + (305674060236019269482855662687540245367673558263870916182645092391420211521908915616 : Int) * 3) * (660553970837616318655544642815907309369862067657901321156539573448680156910099302978095 : Int) = (220490331006108125487997736601323310035321696110897644635029169575284805848221676574981 : Int) * 3 * 660553970837616318655544642815907309369862067657901321156539573448680156910099302978095 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G021082P02LogY ^ 2) * q11EdgeS000G021082P02LogH2)) = N3.frac (220490331006108125487997736601323310035321696110897644635029169575284805848221676574981) (660553970837616318655544642815907309369862067657901321156539573448680156910099302978095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (660553970837616318655544642815907309369862067657901321156539573448680156910099302978095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (660553970837616318655544642815907309369862067657901321156539573448680156910099302978095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (220490331006108125487997736601323310035321696110897644635029169575284805848221676574981 : Int) * 660553970837616318655544642815907309369862067657901321156539573448680156910099302978095 = (220490331006108125487997736601323310035321696110897644635029169575284805848221676574981 : Int) * 660553970837616318655544642815907309369862067657901321156539573448680156910099302978095 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G021082P02LogY ^ 2) * q11EdgeS000G021082P02LogH2)) = q11EdgeS000G021082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082P02LogY ^ 2) 1 4 q11EdgeS000G021082P02LogH2 q11EdgeS000G021082P02LogH1 q11EdgeS000G021082P02LogH2_exact hBridge32
theorem q11EdgeS000G021082P02LogH0_exact : hsum (q11EdgeS000G021082P02LogY ^ 2) 0 6 = q11EdgeS000G021082P02LogH0 := by
  have hBridge1 : q11EdgeS000G021082P02LogY = N3.frac (-1575666841) (32784071527) := rfl
  have hInt2 : (32784071527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (32784071527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1074795345887452111729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1575666841 : Int) * (-1575666841 : Int) * (1074795345887452111729 : Int) = (2482725993826919281 : Int) * 32784071527 * 32784071527 := rfl
  have hBridge6 : (q11EdgeS000G021082P02LogY * q11EdgeS000G021082P02LogY) = N3.frac (2482725993826919281) (1074795345887452111729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P02LogY ^ 2) = (q11EdgeS000G021082P02LogY * q11EdgeS000G021082P02LogY) := pow_two q11EdgeS000G021082P02LogY
  have hBridge8 : (q11EdgeS000G021082P02LogY ^ 2) = N3.frac (2482725993826919281) (1074795345887452111729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P02LogH0 = N3.frac (710507750639922152708735506205681005206314088882432313595307138357781054262208978742648821608879517210684916) (709960333563745786517834925477758939483812604304197992700857550463597098076032418786367841002776386379576255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082P02LogH1 = N3.frac (220490331006108125487997736601323310035321696110897644635029169575284805848221676574981) (660553970837616318655544642815907309369862067657901321156539573448680156910099302978095) := rfl
  have hInt19 : (1074795345887452111729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (660553970837616318655544642815907309369862067657901321156539573448680156910099302978095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (709960333563745786517834925477758939483812604304197992700857550463597098076032418786367841002776386379576255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2482725993826919281 : Int) * (220490331006108125487997736601323310035321696110897644635029169575284805848221676574981 : Int) * (709960333563745786517834925477758939483812604304197992700857550463597098076032418786367841002776386379576255 : Int) = (547417076176366190900580727922065722501484578234320894449587894183956186176559956280980606103130831108661 : Int) * 1074795345887452111729 * 660553970837616318655544642815907309369862067657901321156539573448680156910099302978095 := rfl
  have hBridge23 : ((q11EdgeS000G021082P02LogY ^ 2) * q11EdgeS000G021082P02LogH1) = N3.frac (547417076176366190900580727922065722501484578234320894449587894183956186176559956280980606103130831108661) (709960333563745786517834925477758939483812604304197992700857550463597098076032418786367841002776386379576255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (709960333563745786517834925477758939483812604304197992700857550463597098076032418786367841002776386379576255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (709960333563745786517834925477758939483812604304197992700857550463597098076032418786367841002776386379576255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 709960333563745786517834925477758939483812604304197992700857550463597098076032418786367841002776386379576255 + (547417076176366190900580727922065722501484578234320894449587894183956186176559956280980606103130831108661 : Int) * 1) * (709960333563745786517834925477758939483812604304197992700857550463597098076032418786367841002776386379576255 : Int) = (710507750639922152708735506205681005206314088882432313595307138357781054262208978742648821608879517210684916 : Int) * 1 * 709960333563745786517834925477758939483812604304197992700857550463597098076032418786367841002776386379576255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G021082P02LogY ^ 2) * q11EdgeS000G021082P02LogH1)) = N3.frac (710507750639922152708735506205681005206314088882432313595307138357781054262208978742648821608879517210684916) (709960333563745786517834925477758939483812604304197992700857550463597098076032418786367841002776386379576255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (709960333563745786517834925477758939483812604304197992700857550463597098076032418786367841002776386379576255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (709960333563745786517834925477758939483812604304197992700857550463597098076032418786367841002776386379576255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (710507750639922152708735506205681005206314088882432313595307138357781054262208978742648821608879517210684916 : Int) * 709960333563745786517834925477758939483812604304197992700857550463597098076032418786367841002776386379576255 = (710507750639922152708735506205681005206314088882432313595307138357781054262208978742648821608879517210684916 : Int) * 709960333563745786517834925477758939483812604304197992700857550463597098076032418786367841002776386379576255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G021082P02LogY ^ 2) * q11EdgeS000G021082P02LogH1)) = q11EdgeS000G021082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082P02LogY ^ 2) 0 5 q11EdgeS000G021082P02LogH1 q11EdgeS000G021082P02LogH0 q11EdgeS000G021082P02LogH1_exact hBridge32
theorem q11EdgeS000G021082P02LogP0_exact : (q11EdgeS000G021082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G021082P02LogP0 := by
  have hBridge1 : q11EdgeS000G021082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G021082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G021082P02LogP1_exact : (q11EdgeS000G021082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G021082P02LogP1 := by
  have hBridge1 : q11EdgeS000G021082P02LogP1 = N3.frac (2482725993826919281) (1074795345887452111729) := rfl
  have hBridge2 : q11EdgeS000G021082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G021082P02LogY = N3.frac (-1575666841) (32784071527) := rfl
  have hInt4 : (32784071527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32784071527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1074795345887452111729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1575666841 : Int) * (-1575666841 : Int) * (1074795345887452111729 : Int) = (2482725993826919281 : Int) * 32784071527 * 32784071527 := rfl
  have hBridge8 : (q11EdgeS000G021082P02LogY * q11EdgeS000G021082P02LogY) = N3.frac (2482725993826919281) (1074795345887452111729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P02LogY ^ 2) = (q11EdgeS000G021082P02LogY * q11EdgeS000G021082P02LogY) := pow_two q11EdgeS000G021082P02LogY
  have hBridge10 : (q11EdgeS000G021082P02LogY ^ 2) = N3.frac (2482725993826919281) (1074795345887452111729) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1074795345887452111729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1074795345887452111729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2482725993826919281 : Int) * (1074795345887452111729 : Int) = (2482725993826919281 : Int) * 1 * 1074795345887452111729 := rfl
  have hBridge15 : (q11EdgeS000G021082P02LogP0 * (q11EdgeS000G021082P02LogY ^ 2)) = N3.frac (2482725993826919281) (1074795345887452111729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1074795345887452111729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1074795345887452111729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2482725993826919281 : Int) * 1074795345887452111729 = (2482725993826919281 : Int) * 1074795345887452111729 := rfl
  have hBridge19 : (q11EdgeS000G021082P02LogP0 * (q11EdgeS000G021082P02LogY ^ 2)) = q11EdgeS000G021082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P02LogY ^ 2) 0 q11EdgeS000G021082P02LogP0 q11EdgeS000G021082P02LogP1 q11EdgeS000G021082P02LogP0_exact hBridge19
theorem q11EdgeS000G021082P02LogP2_exact : (q11EdgeS000G021082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G021082P02LogP2 := by
  have hBridge1 : q11EdgeS000G021082P02LogP2 = N3.frac (6163928360423864035786937563289556961) (1155185035541327822981069453622261499369441) := rfl
  have hBridge2 : q11EdgeS000G021082P02LogP1 = N3.frac (2482725993826919281) (1074795345887452111729) := rfl
  have hBridge3 : q11EdgeS000G021082P02LogY = N3.frac (-1575666841) (32784071527) := rfl
  have hInt4 : (32784071527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32784071527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1074795345887452111729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1575666841 : Int) * (-1575666841 : Int) * (1074795345887452111729 : Int) = (2482725993826919281 : Int) * 32784071527 * 32784071527 := rfl
  have hBridge8 : (q11EdgeS000G021082P02LogY * q11EdgeS000G021082P02LogY) = N3.frac (2482725993826919281) (1074795345887452111729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P02LogY ^ 2) = (q11EdgeS000G021082P02LogY * q11EdgeS000G021082P02LogY) := pow_two q11EdgeS000G021082P02LogY
  have hBridge10 : (q11EdgeS000G021082P02LogY ^ 2) = N3.frac (2482725993826919281) (1074795345887452111729) := hBridge9.trans hBridge8
  have hInt11 : (1074795345887452111729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1074795345887452111729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1155185035541327822981069453622261499369441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2482725993826919281 : Int) * (2482725993826919281 : Int) * (1155185035541327822981069453622261499369441 : Int) = (6163928360423864035786937563289556961 : Int) * 1074795345887452111729 * 1074795345887452111729 := rfl
  have hBridge15 : (q11EdgeS000G021082P02LogP1 * (q11EdgeS000G021082P02LogY ^ 2)) = N3.frac (6163928360423864035786937563289556961) (1155185035541327822981069453622261499369441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1155185035541327822981069453622261499369441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1155185035541327822981069453622261499369441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6163928360423864035786937563289556961 : Int) * 1155185035541327822981069453622261499369441 = (6163928360423864035786937563289556961 : Int) * 1155185035541327822981069453622261499369441 := rfl
  have hBridge19 : (q11EdgeS000G021082P02LogP1 * (q11EdgeS000G021082P02LogY ^ 2)) = q11EdgeS000G021082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P02LogY ^ 2) 1 q11EdgeS000G021082P02LogP1 q11EdgeS000G021082P02LogP2 q11EdgeS000G021082P02LogP1_exact hBridge19
theorem q11EdgeS000G021082P02LogP3_exact : (q11EdgeS000G021082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G021082P02LogP3 := by
  have hBridge1 : q11EdgeS000G021082P02LogP3 = N3.frac (15303345164511270947083322601961758331556079709998665041) (1241587499838650098487928767032112430502887817952209217380273489) := rfl
  have hBridge2 : q11EdgeS000G021082P02LogP2 = N3.frac (6163928360423864035786937563289556961) (1155185035541327822981069453622261499369441) := rfl
  have hBridge3 : q11EdgeS000G021082P02LogY = N3.frac (-1575666841) (32784071527) := rfl
  have hInt4 : (32784071527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32784071527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1074795345887452111729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1575666841 : Int) * (-1575666841 : Int) * (1074795345887452111729 : Int) = (2482725993826919281 : Int) * 32784071527 * 32784071527 := rfl
  have hBridge8 : (q11EdgeS000G021082P02LogY * q11EdgeS000G021082P02LogY) = N3.frac (2482725993826919281) (1074795345887452111729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P02LogY ^ 2) = (q11EdgeS000G021082P02LogY * q11EdgeS000G021082P02LogY) := pow_two q11EdgeS000G021082P02LogY
  have hBridge10 : (q11EdgeS000G021082P02LogY ^ 2) = N3.frac (2482725993826919281) (1074795345887452111729) := hBridge9.trans hBridge8
  have hInt11 : (1155185035541327822981069453622261499369441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1074795345887452111729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1241587499838650098487928767032112430502887817952209217380273489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6163928360423864035786937563289556961 : Int) * (2482725993826919281 : Int) * (1241587499838650098487928767032112430502887817952209217380273489 : Int) = (15303345164511270947083322601961758331556079709998665041 : Int) * 1155185035541327822981069453622261499369441 * 1074795345887452111729 := rfl
  have hBridge15 : (q11EdgeS000G021082P02LogP2 * (q11EdgeS000G021082P02LogY ^ 2)) = N3.frac (15303345164511270947083322601961758331556079709998665041) (1241587499838650098487928767032112430502887817952209217380273489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1241587499838650098487928767032112430502887817952209217380273489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1241587499838650098487928767032112430502887817952209217380273489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15303345164511270947083322601961758331556079709998665041 : Int) * 1241587499838650098487928767032112430502887817952209217380273489 = (15303345164511270947083322601961758331556079709998665041 : Int) * 1241587499838650098487928767032112430502887817952209217380273489 := rfl
  have hBridge19 : (q11EdgeS000G021082P02LogP2 * (q11EdgeS000G021082P02LogY ^ 2)) = q11EdgeS000G021082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P02LogY ^ 2) 2 q11EdgeS000G021082P02LogP2 q11EdgeS000G021082P02LogP3 q11EdgeS000G021082P02LogP2_exact hBridge19
theorem q11EdgeS000G021082P02LogP4_exact : (q11EdgeS000G021082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G021082P02LogP4 := by
  have hBridge1 : q11EdgeS000G021082P02LogP4 = N3.frac (37994012832437624702121979448653180374843857622219700737561895319663555521) (1334452466338618825566756854173550119939115288197780446780888027169050822040604652481) := rfl
  have hBridge2 : q11EdgeS000G021082P02LogP3 = N3.frac (15303345164511270947083322601961758331556079709998665041) (1241587499838650098487928767032112430502887817952209217380273489) := rfl
  have hBridge3 : q11EdgeS000G021082P02LogY = N3.frac (-1575666841) (32784071527) := rfl
  have hInt4 : (32784071527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32784071527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1074795345887452111729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1575666841 : Int) * (-1575666841 : Int) * (1074795345887452111729 : Int) = (2482725993826919281 : Int) * 32784071527 * 32784071527 := rfl
  have hBridge8 : (q11EdgeS000G021082P02LogY * q11EdgeS000G021082P02LogY) = N3.frac (2482725993826919281) (1074795345887452111729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P02LogY ^ 2) = (q11EdgeS000G021082P02LogY * q11EdgeS000G021082P02LogY) := pow_two q11EdgeS000G021082P02LogY
  have hBridge10 : (q11EdgeS000G021082P02LogY ^ 2) = N3.frac (2482725993826919281) (1074795345887452111729) := hBridge9.trans hBridge8
  have hInt11 : (1241587499838650098487928767032112430502887817952209217380273489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1074795345887452111729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1334452466338618825566756854173550119939115288197780446780888027169050822040604652481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15303345164511270947083322601961758331556079709998665041 : Int) * (2482725993826919281 : Int) * (1334452466338618825566756854173550119939115288197780446780888027169050822040604652481 : Int) = (37994012832437624702121979448653180374843857622219700737561895319663555521 : Int) * 1241587499838650098487928767032112430502887817952209217380273489 * 1074795345887452111729 := rfl
  have hBridge15 : (q11EdgeS000G021082P02LogP3 * (q11EdgeS000G021082P02LogY ^ 2)) = N3.frac (37994012832437624702121979448653180374843857622219700737561895319663555521) (1334452466338618825566756854173550119939115288197780446780888027169050822040604652481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1334452466338618825566756854173550119939115288197780446780888027169050822040604652481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1334452466338618825566756854173550119939115288197780446780888027169050822040604652481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37994012832437624702121979448653180374843857622219700737561895319663555521 : Int) * 1334452466338618825566756854173550119939115288197780446780888027169050822040604652481 = (37994012832437624702121979448653180374843857622219700737561895319663555521 : Int) * 1334452466338618825566756854173550119939115288197780446780888027169050822040604652481 := rfl
  have hBridge19 : (q11EdgeS000G021082P02LogP3 * (q11EdgeS000G021082P02LogY ^ 2)) = q11EdgeS000G021082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P02LogY ^ 2) 3 q11EdgeS000G021082P02LogP3 q11EdgeS000G021082P02LogP4 q11EdgeS000G021082P02LogP3_exact hBridge19
theorem q11EdgeS000G021082P02LogP5_exact : (q11EdgeS000G021082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G021082P02LogP5 := by
  have hBridge1 : q11EdgeS000G021082P02LogP5 = N3.frac (94328723268886426172841214729809606178719392969005218610058473514413605477518809846328900401) (1434263300128779366702696819146987756532954756170096954951227374673933531466732159164379476773285629049649) := rfl
  have hBridge2 : q11EdgeS000G021082P02LogP4 = N3.frac (37994012832437624702121979448653180374843857622219700737561895319663555521) (1334452466338618825566756854173550119939115288197780446780888027169050822040604652481) := rfl
  have hBridge3 : q11EdgeS000G021082P02LogY = N3.frac (-1575666841) (32784071527) := rfl
  have hInt4 : (32784071527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32784071527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1074795345887452111729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1575666841 : Int) * (-1575666841 : Int) * (1074795345887452111729 : Int) = (2482725993826919281 : Int) * 32784071527 * 32784071527 := rfl
  have hBridge8 : (q11EdgeS000G021082P02LogY * q11EdgeS000G021082P02LogY) = N3.frac (2482725993826919281) (1074795345887452111729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P02LogY ^ 2) = (q11EdgeS000G021082P02LogY * q11EdgeS000G021082P02LogY) := pow_two q11EdgeS000G021082P02LogY
  have hBridge10 : (q11EdgeS000G021082P02LogY ^ 2) = N3.frac (2482725993826919281) (1074795345887452111729) := hBridge9.trans hBridge8
  have hInt11 : (1334452466338618825566756854173550119939115288197780446780888027169050822040604652481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1074795345887452111729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1434263300128779366702696819146987756532954756170096954951227374673933531466732159164379476773285629049649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37994012832437624702121979448653180374843857622219700737561895319663555521 : Int) * (2482725993826919281 : Int) * (1434263300128779366702696819146987756532954756170096954951227374673933531466732159164379476773285629049649 : Int) = (94328723268886426172841214729809606178719392969005218610058473514413605477518809846328900401 : Int) * 1334452466338618825566756854173550119939115288197780446780888027169050822040604652481 * 1074795345887452111729 := rfl
  have hBridge15 : (q11EdgeS000G021082P02LogP4 * (q11EdgeS000G021082P02LogY ^ 2)) = N3.frac (94328723268886426172841214729809606178719392969005218610058473514413605477518809846328900401) (1434263300128779366702696819146987756532954756170096954951227374673933531466732159164379476773285629049649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1434263300128779366702696819146987756532954756170096954951227374673933531466732159164379476773285629049649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1434263300128779366702696819146987756532954756170096954951227374673933531466732159164379476773285629049649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (94328723268886426172841214729809606178719392969005218610058473514413605477518809846328900401 : Int) * 1434263300128779366702696819146987756532954756170096954951227374673933531466732159164379476773285629049649 = (94328723268886426172841214729809606178719392969005218610058473514413605477518809846328900401 : Int) * 1434263300128779366702696819146987756532954756170096954951227374673933531466732159164379476773285629049649 := rfl
  have hBridge19 : (q11EdgeS000G021082P02LogP4 * (q11EdgeS000G021082P02LogY ^ 2)) = q11EdgeS000G021082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P02LogY ^ 2) 4 q11EdgeS000G021082P02LogP4 q11EdgeS000G021082P02LogP5 q11EdgeS000G021082P02LogP4_exact hBridge19
theorem q11EdgeS000G021082P02LogP6_exact : (q11EdgeS000G021082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G021082P02LogP6 := by
  have hBridge1 : q11EdgeS000G021082P02LogP6 = N3.frac (234192373224170498447343927672898220212540809185530497530525754102414090758379568129992612554772838002115531681) (1541539519755589958338796306792920871364858596011709049323420719330253968314669752342808076810727321156319957557704152436233121) := rfl
  have hBridge2 : q11EdgeS000G021082P02LogP5 = N3.frac (94328723268886426172841214729809606178719392969005218610058473514413605477518809846328900401) (1434263300128779366702696819146987756532954756170096954951227374673933531466732159164379476773285629049649) := rfl
  have hBridge3 : q11EdgeS000G021082P02LogY = N3.frac (-1575666841) (32784071527) := rfl
  have hInt4 : (32784071527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32784071527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1074795345887452111729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1575666841 : Int) * (-1575666841 : Int) * (1074795345887452111729 : Int) = (2482725993826919281 : Int) * 32784071527 * 32784071527 := rfl
  have hBridge8 : (q11EdgeS000G021082P02LogY * q11EdgeS000G021082P02LogY) = N3.frac (2482725993826919281) (1074795345887452111729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P02LogY ^ 2) = (q11EdgeS000G021082P02LogY * q11EdgeS000G021082P02LogY) := pow_two q11EdgeS000G021082P02LogY
  have hBridge10 : (q11EdgeS000G021082P02LogY ^ 2) = N3.frac (2482725993826919281) (1074795345887452111729) := hBridge9.trans hBridge8
  have hInt11 : (1434263300128779366702696819146987756532954756170096954951227374673933531466732159164379476773285629049649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1074795345887452111729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1541539519755589958338796306792920871364858596011709049323420719330253968314669752342808076810727321156319957557704152436233121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (94328723268886426172841214729809606178719392969005218610058473514413605477518809846328900401 : Int) * (2482725993826919281 : Int) * (1541539519755589958338796306792920871364858596011709049323420719330253968314669752342808076810727321156319957557704152436233121 : Int) = (234192373224170498447343927672898220212540809185530497530525754102414090758379568129992612554772838002115531681 : Int) * 1434263300128779366702696819146987756532954756170096954951227374673933531466732159164379476773285629049649 * 1074795345887452111729 := rfl
  have hBridge15 : (q11EdgeS000G021082P02LogP5 * (q11EdgeS000G021082P02LogY ^ 2)) = N3.frac (234192373224170498447343927672898220212540809185530497530525754102414090758379568129992612554772838002115531681) (1541539519755589958338796306792920871364858596011709049323420719330253968314669752342808076810727321156319957557704152436233121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1541539519755589958338796306792920871364858596011709049323420719330253968314669752342808076810727321156319957557704152436233121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1541539519755589958338796306792920871364858596011709049323420719330253968314669752342808076810727321156319957557704152436233121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (234192373224170498447343927672898220212540809185530497530525754102414090758379568129992612554772838002115531681 : Int) * 1541539519755589958338796306792920871364858596011709049323420719330253968314669752342808076810727321156319957557704152436233121 = (234192373224170498447343927672898220212540809185530497530525754102414090758379568129992612554772838002115531681 : Int) * 1541539519755589958338796306792920871364858596011709049323420719330253968314669752342808076810727321156319957557704152436233121 := rfl
  have hBridge19 : (q11EdgeS000G021082P02LogP5 * (q11EdgeS000G021082P02LogY ^ 2)) = q11EdgeS000G021082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P02LogY ^ 2) 5 q11EdgeS000G021082P02LogP5 q11EdgeS000G021082P02LogP6 q11EdgeS000G021082P02LogP5_exact hBridge19
def q11EdgeS000G021082P02LogPositive : QI := ⟨((1418475902557 : Rat) / 1099511627776), ((1418475902559 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G021082P02LogPositive_exact : logPos q11EdgeS000G021082P02LogArgument q11EdgeS000G021082P02LogK = q11EdgeS000G021082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G021082P02LogArgument q11EdgeS000G021082P02LogK q11EdgeS000G021082P02LogDown q11EdgeS000G021082P02LogUp q11EdgeS000G021082P02LogY q11EdgeS000G021082P02LogH0 q11EdgeS000G021082P02LogP6 q11EdgeS000G021082P02LogPositive
    q11EdgeS000G021082P02LogDown_exact q11EdgeS000G021082P02LogUp_exact q11EdgeS000G021082P02LogY_exact q11EdgeS000G021082P02LogH0_exact q11EdgeS000G021082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082P02LogDown = N3.frac (15604202343) (17179869184) := rfl
  have hBridge5 : q11EdgeS000G021082P02LogUp = N3.frac (998668949953) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G021082P02LogY = N3.frac (-1575666841) (32784071527) := rfl
  have hBridge7 : q11EdgeS000G021082P02LogH0 = N3.frac (710507750639922152708735506205681005206314088882432313595307138357781054262208978742648821608879517210684916) (709960333563745786517834925477758939483812604304197992700857550463597098076032418786367841002776386379576255) := rfl
  have hBridge8 : q11EdgeS000G021082P02LogP6 = N3.frac (234192373224170498447343927672898220212540809185530497530525754102414090758379568129992612554772838002115531681) (1541539519755589958338796306792920871364858596011709049323420719330253968314669752342808076810727321156319957557704152436233121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (17179869184 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17179869183 rfl
  have hInt11 : (0 : Int) * 17179869184 < (15604202343 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15604202342 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G021082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (32784071527 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32784071526 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-1575666841 : Int) * 1 < (0 : Int) * 32784071527 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1575666840 rfl
  have hBridge16 : q11EdgeS000G021082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G021082P02LogY) = N3.frac (1575666841) (32784071527) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-1575666841) (32784071527))
  have hInt18 : (32784071527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (709960333563745786517834925477758939483812604304197992700857550463597098076032418786367841002776386379576255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23275390356886620679245572458041563719700976878172975059074737848636579273034280901863101831967584456654616515870791385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-1575666841 : Int) * (710507750639922152708735506205681005206314088882432313595307138357781054262208978742648821608879517210684916 : Int) * (23275390356886620679245572458041563719700976878172975059074737848636579273034280901863101831967584456654616515870791385 : Int) = (-1119523502956821866844492868167641285727137473683175343959038951120954801538984407217265620716835726432965033040070356 : Int) * 32784071527 * 709960333563745786517834925477758939483812604304197992700857550463597098076032418786367841002776386379576255 := rfl
  have hBridge22 : (q11EdgeS000G021082P02LogY * q11EdgeS000G021082P02LogH0) = N3.frac (-1119523502956821866844492868167641285727137473683175343959038951120954801538984407217265620716835726432965033040070356) (23275390356886620679245572458041563719700976878172975059074737848636579273034280901863101831967584456654616515870791385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (23275390356886620679245572458041563719700976878172975059074737848636579273034280901863101831967584456654616515870791385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23275390356886620679245572458041563719700976878172975059074737848636579273034280901863101831967584456654616515870791385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1119523502956821866844492868167641285727137473683175343959038951120954801538984407217265620716835726432965033040070356 : Int) * (23275390356886620679245572458041563719700976878172975059074737848636579273034280901863101831967584456654616515870791385 : Int) = (-2239047005913643733688985736335282571454274947366350687918077902241909603077968814434531241433671452865930066080140712 : Int) * 1 * 23275390356886620679245572458041563719700976878172975059074737848636579273034280901863101831967584456654616515870791385 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G021082P02LogY * q11EdgeS000G021082P02LogH0)) = N3.frac (-2239047005913643733688985736335282571454274947366350687918077902241909603077968814434531241433671452865930066080140712) (23275390356886620679245572458041563719700976878172975059074737848636579273034280901863101831967584456654616515870791385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (32784071527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1541539519755589958338796306792920871364858596011709049323420719330253968314669752342808076810727321156319957557704152436233121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (50537941877364490752262048220982553824076690325888666402532195818836837632303724804189995814196194537681893836669377163374377945310445767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1575666841 : Int) * (234192373224170498447343927672898220212540809185530497530525754102414090758379568129992612554772838002115531681 : Int) * (50537941877364490752262048220982553824076690325888666402532195818836837632303724804189995814196194537681893836669377163374377945310445767 : Int) = (369009156904421714133921811356888019956816525392948621953081816035693600859143228394329737177515857127398131120836689721 : Int) * 32784071527 * 1541539519755589958338796306792920871364858596011709049323420719330253968314669752342808076810727321156319957557704152436233121 := rfl
  have hBridge32 : ((-q11EdgeS000G021082P02LogY) * q11EdgeS000G021082P02LogP6) = N3.frac (369009156904421714133921811356888019956816525392948621953081816035693600859143228394329737177515857127398131120836689721) (50537941877364490752262048220982553824076690325888666402532195818836837632303724804189995814196194537681893836669377163374377945310445767) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (32784071527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (32784071527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1074795345887452111729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-1575666841 : Int) * (-1575666841 : Int) * (1074795345887452111729 : Int) = (2482725993826919281 : Int) * 32784071527 * 32784071527 := rfl
  have hBridge37 : (q11EdgeS000G021082P02LogY * q11EdgeS000G021082P02LogY) = N3.frac (2482725993826919281) (1074795345887452111729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G021082P02LogY ^ 2) = (q11EdgeS000G021082P02LogY * q11EdgeS000G021082P02LogY) := pow_two q11EdgeS000G021082P02LogY
  have hBridge39 : (q11EdgeS000G021082P02LogY ^ 2) = N3.frac (2482725993826919281) (1074795345887452111729) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1074795345887452111729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1074795345887452111729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1074795345887452111729 - (2482725993826919281 : Int) * 1) * (1074795345887452111729 : Int) = (1072312619893625192448 : Int) * 1 * 1074795345887452111729 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G021082P02LogY ^ 2)) = N3.frac (1072312619893625192448) (1074795345887452111729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (50537941877364490752262048220982553824076690325888666402532195818836837632303724804189995814196194537681893836669377163374377945310445767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1074795345887452111729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (50421201641696792108275774855038420142216681206652014166442494842440975107619229248355902853999118763962137036666138533160934369136738304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1072312619893625192448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (369009156904421714133921811356888019956816525392948621953081816035693600859143228394329737177515857127398131120836689721 : Int) * 1074795345887452111729 * (50421201641696792108275774855038420142216681206652014166442494842440975107619229248355902853999118763962137036666138533160934369136738304 : Int) = (369009156904421714133921811356888019956816525392948621953081816035693600859143228394329737177515857127398131120836689721 : Int) * 50537941877364490752262048220982553824076690325888666402532195818836837632303724804189995814196194537681893836669377163374377945310445767 * (1072312619893625192448 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G021082P02LogY) * q11EdgeS000G021082P02LogP6) / ((1 : Rat) - (q11EdgeS000G021082P02LogY ^ 2))) = N3.frac (369009156904421714133921811356888019956816525392948621953081816035693600859143228394329737177515857127398131120836689721) (50421201641696792108275774855038420142216681206652014166442494842440975107619229248355902853999118763962137036666138533160934369136738304) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (50421201641696792108275774855038420142216681206652014166442494842440975107619229248355902853999118763962137036666138533160934369136738304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (25210600820848396054137887427519210071108340603326007083221247421220487553809614624177951426999559381981068518333069266580467184568369152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (369009156904421714133921811356888019956816525392948621953081816035693600859143228394329737177515857127398131120836689721 : Int) * (25210600820848396054137887427519210071108340603326007083221247421220487553809614624177951426999559381981068518333069266580467184568369152 : Int) = (369009156904421714133921811356888019956816525392948621953081816035693600859143228394329737177515857127398131120836689721 : Int) * 1 * 50421201641696792108275774855038420142216681206652014166442494842440975107619229248355902853999118763962137036666138533160934369136738304 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G021082P02LogY) * q11EdgeS000G021082P02LogP6) / ((1 : Rat) - (q11EdgeS000G021082P02LogY ^ 2)))) = N3.frac (369009156904421714133921811356888019956816525392948621953081816035693600859143228394329737177515857127398131120836689721) (25210600820848396054137887427519210071108340603326007083221247421220487553809614624177951426999559381981068518333069266580467184568369152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G021082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G021082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G021082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G021082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((998668949953 : Int) * 17179869184 - (15604202343 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 17179869184 := rfl
  have hBridge71 : (q11EdgeS000G021082P02LogUp - q11EdgeS000G021082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (998668949952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (15604202343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 17179869184 * (998668949952 : Int) = (1 : Int) * 1099511627776 * (15604202343 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G021082P02LogUp - q11EdgeS000G021082P02LogDown) / q11EdgeS000G021082P02LogDown) = N3.frac (1) (998668949952) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (23275390356886620679245572458041563719700976878172975059074737848636579273034280901863101831967584456654616515870791385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (25210600820848396054137887427519210071108340603326007083221247421220487553809614624177951426999559381981068518333069266580467184568369152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (4159749135439985348932751425540669661732876199548791168731505824501380446378586412989361985454927298026876305524956428985777085453780910080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2239047005913643733688985736335282571454274947366350687918077902241909603077968814434531241433671452865930066080140712 : Int) * 25210600820848396054137887427519210071108340603326007083221247421220487553809614624177951426999559381981068518333069266580467184568369152 - (369009156904421714133921811356888019956816525392948621953081816035693600859143228394329737177515857127398131120836689721 : Int) * 23275390356886620679245572458041563719700976878172975059074737848636579273034280901863101831967584456654616515870791385) * (4159749135439985348932751425540669661732876199548791168731505824501380446378586412989361985454927298026876305524956428985777085453780910080 : Int) = (-400159726829372829463956372891259408082387554173987529492467686011405557572994612607475204173143006952912222377409637223461606396707094461 : Int) * 23275390356886620679245572458041563719700976878172975059074737848636579273034280901863101831967584456654616515870791385 * 25210600820848396054137887427519210071108340603326007083221247421220487553809614624177951426999559381981068518333069266580467184568369152 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G021082P02LogY * q11EdgeS000G021082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G021082P02LogY) * q11EdgeS000G021082P02LogP6) / ((1 : Rat) - (q11EdgeS000G021082P02LogY ^ 2))))) = N3.frac (-400159726829372829463956372891259408082387554173987529492467686011405557572994612607475204173143006952912222377409637223461606396707094461) (4159749135439985348932751425540669661732876199548791168731505824501380446378586412989361985454927298026876305524956428985777085453780910080) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G021082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4159749135439985348932751425540669661732876199548791168731505824501380446378586412989361985454927298026876305524956428985777085453780910080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (396704591316221747296595709375445333646094913439635388253355581712854427945955888079582403703205804636657362511153834246232708497408000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-400159726829372829463956372891259408082387554173987529492467686011405557572994612607475204173143006952912222377409637223461606396707094461 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 4159749135439985348932751425540669661732876199548791168731505824501380446378586412989361985454927298026876305524956428985777085453780910080) * (396704591316221747296595709375445333646094913439635388253355581712854427945955888079582403703205804636657362511153834246232708497408000000000000000000000 : Int) = (511787132578317547962782919016067820549015309176591528745005894310890973668045854957055125098249972368406197280051455734594039523398980815103793324904147 : Int) * 4159749135439985348932751425540669661732876199548791168731505824501380446378586412989361985454927298026876305524956428985777085453780910080 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G021082P02LogY * q11EdgeS000G021082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G021082P02LogY) * q11EdgeS000G021082P02LogP6) / ((1 : Rat) - (q11EdgeS000G021082P02LogY ^ 2))))) + ((q11EdgeS000G021082P02LogK : Rat) * L2.lo)) = N3.frac (511787132578317547962782919016067820549015309176591528745005894310890973668045854957055125098249972368406197280051455734594039523398980815103793324904147) (396704591316221747296595709375445333646094913439635388253355581712854427945955888079582403703205804636657362511153834246232708497408000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (23275390356886620679245572458041563719700976878172975059074737848636579273034280901863101831967584456654616515870791385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (25210600820848396054137887427519210071108340603326007083221247421220487553809614624177951426999559381981068518333069266580467184568369152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (4159749135439985348932751425540669661732876199548791168731505824501380446378586412989361985454927298026876305524956428985777085453780910080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2239047005913643733688985736335282571454274947366350687918077902241909603077968814434531241433671452865930066080140712 : Int) * 25210600820848396054137887427519210071108340603326007083221247421220487553809614624177951426999559381981068518333069266580467184568369152 + (369009156904421714133921811356888019956816525392948621953081816035693600859143228394329737177515857127398131120836689721 : Int) * 23275390356886620679245572458041563719700976878172975059074737848636579273034280901863101831967584456654616515870791385) * (4159749135439985348932751425540669661732876199548791168731505824501380446378586412989361985454927298026876305524956428985777085453780910080 : Int) = (-400159726829372707690934594432093743888189806400940943743014306338360313055995320828586920655877636824098953797176785182078336520599486531 : Int) * 23275390356886620679245572458041563719700976878172975059074737848636579273034280901863101831967584456654616515870791385 * 25210600820848396054137887427519210071108340603326007083221247421220487553809614624177951426999559381981068518333069266580467184568369152 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G021082P02LogY * q11EdgeS000G021082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G021082P02LogY) * q11EdgeS000G021082P02LogP6) / ((1 : Rat) - (q11EdgeS000G021082P02LogY ^ 2))))) = N3.frac (-400159726829372707690934594432093743888189806400940943743014306338360313055995320828586920655877636824098953797176785182078336520599486531) (4159749135439985348932751425540669661732876199548791168731505824501380446378586412989361985454927298026876305524956428985777085453780910080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (4159749135439985348932751425540669661732876199548791168731505824501380446378586412989361985454927298026876305524956428985777085453780910080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (998668949952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (4159749135439985348932751425540669661732876199548791168731505824501380446378586412989361985454927298026876305524956428985777085453780910080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-400159726829372707690934594432093743888189806400940943743014306338360313055995320828586920655877636824098953797176785182078336520599486531 : Int) * 998668949952 + (1 : Int) * 4159749135439985348932751425540669661732876199548791168731505824501380446378586412989361985454927298026876305524956428985777085453780910080) * (4159749135439985348932751425540669661732876199548791168731505824501380446378586412989361985454927298026876305524956428985777085453780910080 : Int) = (-400159726825207414341582019257205533902352854384906951801722427000454076927675841404962183524195161497539851189949722369449731772257255491 : Int) * 4159749135439985348932751425540669661732876199548791168731505824501380446378586412989361985454927298026876305524956428985777085453780910080 * 998668949952 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G021082P02LogY * q11EdgeS000G021082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G021082P02LogY) * q11EdgeS000G021082P02LogP6) / ((1 : Rat) - (q11EdgeS000G021082P02LogY ^ 2))))) + ((q11EdgeS000G021082P02LogUp - q11EdgeS000G021082P02LogDown) / q11EdgeS000G021082P02LogDown)) = N3.frac (-400159726825207414341582019257205533902352854384906951801722427000454076927675841404962183524195161497539851189949722369449731772257255491) (4159749135439985348932751425540669661732876199548791168731505824501380446378586412989361985454927298026876305524956428985777085453780910080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G021082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (4159749135439985348932751425540669661732876199548791168731505824501380446378586412989361985454927298026876305524956428985777085453780910080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (396704591316221747296595709375445333646094913439635388253355581712854427945955888079582403703205804636657362511153834246232708497408000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-400159726825207414341582019257205533902352854384906951801722427000454076927675841404962183524195161497539851189949722369449731772257255491 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 4159749135439985348932751425540669661732876199548791168731505824501380446378586412989361985454927298026876305524956428985777085453780910080) * (396704591316221747296595709375445333646094913439635388253355581712854427945955888079582403703205804636657362511153834246232708497408000000000000000000000 : Int) = (511787132578714792905514189987836566436571404551668005511040117048207969573233631794548619279091896871861463770832264130939714728200516595817022902055213 : Int) * 4159749135439985348932751425540669661732876199548791168731505824501380446378586412989361985454927298026876305524956428985777085453780910080 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G021082P02LogY * q11EdgeS000G021082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G021082P02LogY) * q11EdgeS000G021082P02LogP6) / ((1 : Rat) - (q11EdgeS000G021082P02LogY ^ 2))))) + ((q11EdgeS000G021082P02LogUp - q11EdgeS000G021082P02LogDown) / q11EdgeS000G021082P02LogDown)) + ((q11EdgeS000G021082P02LogK : Rat) * L2.hi)) = N3.frac (511787132578714792905514189987836566436571404551668005511040117048207969573233631794548619279091896871861463770832264130939714728200516595817022902055213) (396704591316221747296595709375445333646094913439635388253355581712854427945955888079582403703205804636657362511153834246232708497408000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (396704591316221747296595709375445333646094913439635388253355581712854427945955888079582403703205804636657362511153834246232708497408000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1418475902557 : Int) * 396704591316221747296595709375445333646094913439635388253355581712854427945955888079582403703205804636657362511153834246232708497408000000000000000000000 ≤ (511787132578317547962782919016067820549015309176591528745005894310890973668045854957055125098249972368406197280051455734594039523398980815103793324904147 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 213979372294226324417027253202002626924465316198050730487403573224949499047151635579746161429352190587488815885785268004196541241911085057641907142787072 rfl
  have hInt115 : (511787132578317547962782919016067820549015309176591528745005894310890973668045854957055125098249972368406197280051455734594039523398980815103793324904147 : Int) * 1099511627776 < ((1418475902557 : Int)+1) * 396704591316221747296595709375445333646094913439635388253355581712854427945955888079582403703205804636657362511153834246232708497408000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 182725219021995422879568456173442706721629597241584657765952008487904928898804252499836242273853614049168546625368566242036167255496914942358092857212927 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G021082P02LogY * q11EdgeS000G021082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G021082P02LogY) * q11EdgeS000G021082P02LogP6) / ((1 : Rat) - (q11EdgeS000G021082P02LogY ^ 2))))) + ((q11EdgeS000G021082P02LogK : Rat) * L2.lo))) = N3.frac (1418475902557) 1099511627776 := root129_rdn_cert (1418475902557 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (396704591316221747296595709375445333646094913439635388253355581712854427945955888079582403703205804636657362511153834246232708497408000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1418475902559 : Int)-1) * 396704591316221747296595709375445333646094913439635388253355581712854427945955888079582403703205804636657362511153834246232708497408000000000000000000000 < (511787132578714792905514189987836566436571404551668005511040117048207969573233631794548619279091896871861463770832264130939714728200516595817022902055213 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 254050214586248222627222676495465581639412632267747892264408618135434144632296962087651882664746981629105390461832948167102610021213123688998661456396287 rfl
  have hInt119 : (511787132578714792905514189987836566436571404551668005511040117048207969573233631794548619279091896871861463770832264130939714728200516595817022902055213 : Int) * 1099511627776 ≤ (1418475902559 : Int) * 396704591316221747296595709375445333646094913439635388253355581712854427945955888079582403703205804636657362511153834246232708497408000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 142654376729973524669373032879979752006682281171887495988946963577420283313658925991930521038458823007551972049320886079130098476194876311001338543603712 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G021082P02LogY * q11EdgeS000G021082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G021082P02LogY) * q11EdgeS000G021082P02LogP6) / ((1 : Rat) - (q11EdgeS000G021082P02LogY ^ 2))))) + ((q11EdgeS000G021082P02LogUp - q11EdgeS000G021082P02LogDown) / q11EdgeS000G021082P02LogDown)) + ((q11EdgeS000G021082P02LogK : Rat) * L2.hi))) = N3.frac (1418475902559) 1099511627776 := root129_rup_cert (1418475902559 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G021082P02LogPositive.lo = N3.frac (1418475902557) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G021082P02LogPositive.hi = N3.frac (1418475902559) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1418475902557 : Int) * 1099511627776 = (1418475902557 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G021082P02LogY * q11EdgeS000G021082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G021082P02LogY) * q11EdgeS000G021082P02LogP6) / ((1 : Rat) - (q11EdgeS000G021082P02LogY ^ 2))))) + ((q11EdgeS000G021082P02LogK : Rat) * L2.lo))) = q11EdgeS000G021082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1418475902559 : Int) * 1099511627776 = (1418475902559 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G021082P02LogY * q11EdgeS000G021082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G021082P02LogY) * q11EdgeS000G021082P02LogP6) / ((1 : Rat) - (q11EdgeS000G021082P02LogY ^ 2))))) + ((q11EdgeS000G021082P02LogUp - q11EdgeS000G021082P02LogDown) / q11EdgeS000G021082P02LogDown)) + ((q11EdgeS000G021082P02LogK : Rat) * L2.hi))) = q11EdgeS000G021082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G021082P02LogValue : QI := ⟨((1418475902557 : Rat) / 1099511627776), ((1418475902559 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G021082P02LogValue_exact : logI q11EdgeS000G021082P02LogArgument = q11EdgeS000G021082P02LogValue := by
  refine q11LogI082_exact q11EdgeS000G021082P02LogArgument q11EdgeS000G021082P02LogK q11EdgeS000G021082P02LogPositive q11EdgeS000G021082P02LogValue q11EdgeS000G021082P02LogK_exact q11EdgeS000G021082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082P02LogArgument = N3.frac (354991505678564839748735786055042992095481) (97709378136278240986551522360162025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97709378136278240986551522360162025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97709378136278240986551522360162024999999 rfl
  have hInt7 : (0 : Int) * 97709378136278240986551522360162025000000 < (354991505678564839748735786055042992095481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 354991505678564839748735786055042992095480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G021082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G021082P02LogPositive.lo = N3.frac (1418475902557) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G021082P02LogPositive.hi = N3.frac (1418475902559) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G021082P02LogValue.lo = N3.frac (1418475902557) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G021082P02LogValue.hi = N3.frac (1418475902559) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1418475902557 : Int) * 1099511627776 = (1418475902557 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G021082P02LogPositive.lo = q11EdgeS000G021082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1418475902559 : Int) * 1099511627776 = (1418475902559 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G021082P02LogPositive.hi = q11EdgeS000G021082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G021082P02AtanMagnitude : Rat := ((595694737252422405941 : Rat) / 11801935787500000000)
def q11EdgeS000G021082P02AtanReduced : Rat := ((11801935787500000000 : Rat) / 595694737252422405941)
def q11EdgeS000G021082P02AtanRatio : Rat := ((11801935787500000000 : Rat) / 595694737252422405941)
def q11EdgeS000G021082P02AtanDown : Rat := ((21783582793 : Rat) / 1099511627776)
def q11EdgeS000G021082P02AtanUp : Rat := ((10891791397 : Rat) / 549755813888)
def q11EdgeS000G021082P02AtanIndex : Nat := 0
theorem q11EdgeS000G021082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G021082P02AtanArgument = q11EdgeS000G021082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G021082P02AtanArgument = N3.frac (595694737252422405941) (11801935787500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11801935787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11801935787499999999 rfl
  have hInt5 : (0 : Int) * 11801935787500000000 ≤ (595694737252422405941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 595694737252422405941 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G021082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G021082P02AtanMagnitude = N3.frac (595694737252422405941) (11801935787500000000) := rfl
  have hInt8 : (11801935787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11801935787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (595694737252422405941 : Int) * 11801935787500000000 = (595694737252422405941 : Int) * 11801935787500000000 := rfl
  have hBridge11 : q11EdgeS000G021082P02AtanArgument = q11EdgeS000G021082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G021082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G021082P02AtanMagnitude = q11EdgeS000G021082P02AtanReduced := by
  have hBridge1 : q11EdgeS000G021082P02AtanMagnitude = N3.frac (595694737252422405941) (11801935787500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11801935787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11801935787499999999 rfl
  have hInt5 : (1 : Int) * 11801935787500000000 < (595694737252422405941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 583892801464922405940 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G021082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (11801935787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (595694737252422405941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (595694737252422405941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 11801935787500000000 * (595694737252422405941 : Int) = (11801935787500000000 : Int) * 1 * (595694737252422405941 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G021082P02AtanMagnitude) = N3.frac (11801935787500000000) (595694737252422405941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G021082P02AtanReduced = N3.frac (11801935787500000000) (595694737252422405941) := rfl
  have hInt14 : (595694737252422405941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (595694737252422405941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11801935787500000000 : Int) * 595694737252422405941 = (11801935787500000000 : Int) * 595694737252422405941 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G021082P02AtanMagnitude) = q11EdgeS000G021082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G021082P02AtanIndex_exact : atIdx q11EdgeS000G021082P02AtanReduced = q11EdgeS000G021082P02AtanIndex := by
  have hBridge1 : q11EdgeS000G021082P02AtanReduced = N3.frac (11801935787500000000) (595694737252422405941) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (595694737252422405941 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 595694737252422405940 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (11801935787500000000 : Int) * 8 < (1 : Int) * 595694737252422405941 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 501279250952422405940 rfl
  have hBridge13 : q11EdgeS000G021082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G021082P02AtanIndex]
theorem q11EdgeS000G021082P02AtanRatio_exact : (q11EdgeS000G021082P02AtanReduced - (q11EdgeS000G021082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G021082P02AtanReduced * ((q11EdgeS000G021082P02AtanIndex : Rat) / 4)) = q11EdgeS000G021082P02AtanRatio := by
  have hBridge1 : q11EdgeS000G021082P02AtanReduced = N3.frac (11801935787500000000) (595694737252422405941) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G021082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G021082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G021082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G021082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (595694737252422405941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (595694737252422405941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((11801935787500000000 : Int) * 1 - (0 : Int) * 595694737252422405941) * (595694737252422405941 : Int) = (11801935787500000000 : Int) * 595694737252422405941 * 1 := rfl
  have hBridge16 : (q11EdgeS000G021082P02AtanReduced - ((q11EdgeS000G021082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (11801935787500000000) (595694737252422405941) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (595694737252422405941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11801935787500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 595694737252422405941 * 1 := rfl
  have hBridge22 : (q11EdgeS000G021082P02AtanReduced * ((q11EdgeS000G021082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G021082P02AtanReduced * ((q11EdgeS000G021082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (595694737252422405941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (595694737252422405941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (11801935787500000000 : Int) * 1 * (595694737252422405941 : Int) = (11801935787500000000 : Int) * 595694737252422405941 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G021082P02AtanReduced - ((q11EdgeS000G021082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G021082P02AtanReduced * ((q11EdgeS000G021082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (11801935787500000000) (595694737252422405941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G021082P02AtanRatio = N3.frac (11801935787500000000) (595694737252422405941) := rfl
  have hInt35 : (595694737252422405941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (595694737252422405941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (11801935787500000000 : Int) * 595694737252422405941 = (11801935787500000000 : Int) * 595694737252422405941 := rfl
  have hBridge38 : ((q11EdgeS000G021082P02AtanReduced - ((q11EdgeS000G021082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G021082P02AtanReduced * ((q11EdgeS000G021082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G021082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G021082P02AtanDown_exact : rdn q11EdgeS000G021082P02AtanRatio = q11EdgeS000G021082P02AtanDown := by
  have hBridge1 : q11EdgeS000G021082P02AtanRatio = N3.frac (11801935787500000000) (595694737252422405941) := rfl
  have hInt2 : 0 < (595694737252422405941 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (21783582793 : Int) * 595694737252422405941 ≤ (11801935787500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 329428613975971426787 rfl
  have hInt4 : (11801935787500000000 : Int) * 1099511627776 < ((21783582793 : Int)+1) * 595694737252422405941 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 266266123276450979153 rfl
  have hBridge5 : (rdn q11EdgeS000G021082P02AtanRatio) = N3.frac (21783582793) 1099511627776 := root129_rdn_cert (21783582793 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G021082P02AtanDown = N3.frac (21783582793) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21783582793 : Int) * 1099511627776 = (21783582793 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G021082P02AtanRatio) = q11EdgeS000G021082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G021082P02AtanUp_exact : rup q11EdgeS000G021082P02AtanRatio = q11EdgeS000G021082P02AtanUp := by
  have hBridge1 : q11EdgeS000G021082P02AtanRatio = N3.frac (11801935787500000000) (595694737252422405941) := rfl
  have hInt2 : 0 < (595694737252422405941 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((21783582794 : Int)-1) * 595694737252422405941 < (11801935787500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 329428613975971426786 rfl
  have hInt4 : (11801935787500000000 : Int) * 1099511627776 ≤ (21783582794 : Int) * 595694737252422405941 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 266266123276450979154 rfl
  have hBridge5 : (rup q11EdgeS000G021082P02AtanRatio) = N3.frac (21783582794) 1099511627776 := root129_rup_cert (21783582794 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G021082P02AtanUp = N3.frac (10891791397) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21783582794 : Int) * 549755813888 = (10891791397 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G021082P02AtanRatio) = q11EdgeS000G021082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G021082P02AtanH0 : Rat := ((1278046488636401829719659853319331904416832911044945024595467560585842859625332018724367276201844059198620204340733394178819 : Rat) / (495 * 2 ^ 400))
def q11EdgeS000G021082P02AtanH1 : Rat := ((352354881385153827792381163632179247313709870451719100595727580480213491923413370009968350110474349 : Rat) / (495 * 2 ^ 320))
def q11EdgeS000G021082P02AtanH2 : Rat := ((174868832728785507751155791158062757716518261975699772725002488491222599459 : Rat) / (495 * 2 ^ 240))
def q11EdgeS000G021082P02AtanH3 : Rat := ((144644504084768766671008864820751178767205537281439 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G021082P02AtanH4 : Rat := ((13293913295447225550640295 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G021082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G021082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G021082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G021082P02AtanP1 : Rat := ((474524479299485680849 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G021082P02AtanP2 : Rat := ((225173481454448014435355678375589085360801 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G021082P02AtanP3 : Rat := ((106850329039224339685046670843516652684712185118411666301000049 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G021082P02AtanP4 : Rat := ((50703096750316643894417572970132882584948382775016341752797948998319060044347361601 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G021082P02AtanP5 : Rat := ((24059860584315449980448329275153114380661190061163445281629626637633883649806009912654212601932283679249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G021082P02AtanP6 : Rat := ((11416992815790508201848535143696850877944428008308651470368433214427145717492265556125277707550441187973520626944297498002401 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G021082P02AtanH6_exact : hsum (-q11EdgeS000G021082P02AtanDown ^ 2) 6 0 = q11EdgeS000G021082P02AtanH6 := by
  have hBridge1 : q11EdgeS000G021082P02AtanDown = N3.frac (21783582793) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21783582793 : Int) * (21783582793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (474524479299485680849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G021082P02AtanDown * q11EdgeS000G021082P02AtanDown) = N3.frac (474524479299485680849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P02AtanDown ^ 2) = (q11EdgeS000G021082P02AtanDown * q11EdgeS000G021082P02AtanDown) := pow_two q11EdgeS000G021082P02AtanDown
  have hBridge8 : (q11EdgeS000G021082P02AtanDown ^ 2) = N3.frac (474524479299485680849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082P02AtanDown ^ 2)) = N3.frac (-474524479299485680849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (474524479299485680849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G021082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G021082P02AtanH5_exact : hsum (-q11EdgeS000G021082P02AtanDown ^ 2) 5 1 = q11EdgeS000G021082P02AtanH5 := by
  have hBridge1 : q11EdgeS000G021082P02AtanDown = N3.frac (21783582793) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21783582793 : Int) * (21783582793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (474524479299485680849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G021082P02AtanDown * q11EdgeS000G021082P02AtanDown) = N3.frac (474524479299485680849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P02AtanDown ^ 2) = (q11EdgeS000G021082P02AtanDown * q11EdgeS000G021082P02AtanDown) := pow_two q11EdgeS000G021082P02AtanDown
  have hBridge8 : (q11EdgeS000G021082P02AtanDown ^ 2) = N3.frac (474524479299485680849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082P02AtanDown ^ 2)) = N3.frac (-474524479299485680849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (474524479299485680849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-474524479299485680849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G021082P02AtanDown ^ 2)) * q11EdgeS000G021082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G021082P02AtanDown ^ 2)) * q11EdgeS000G021082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G021082P02AtanDown ^ 2)) * q11EdgeS000G021082P02AtanH6)) = q11EdgeS000G021082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082P02AtanDown ^ 2) 5 0 q11EdgeS000G021082P02AtanH6 q11EdgeS000G021082P02AtanH5 q11EdgeS000G021082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_538f9b586beed3ba : q11EdgeS000G021082P02AtanH4 = N3.frac (13293913295447225550640295) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G021082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P02AtanH4_exact : hsum (-q11EdgeS000G021082P02AtanDown ^ 2) 4 2 = q11EdgeS000G021082P02AtanH4 := by
  have hBridge1 : q11EdgeS000G021082P02AtanDown = N3.frac (21783582793) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21783582793 : Int) * (21783582793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (474524479299485680849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G021082P02AtanDown * q11EdgeS000G021082P02AtanDown) = N3.frac (474524479299485680849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P02AtanDown ^ 2) = (q11EdgeS000G021082P02AtanDown * q11EdgeS000G021082P02AtanDown) := pow_two q11EdgeS000G021082P02AtanDown
  have hBridge8 : (q11EdgeS000G021082P02AtanDown ^ 2) = N3.frac (474524479299485680849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082P02AtanDown ^ 2)) = N3.frac (-474524479299485680849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (474524479299485680849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082P02AtanH4 = N3.frac (13293913295447225550640295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_538f9b586beed3ba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-474524479299485680849 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-474524479299485680849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G021082P02AtanDown ^ 2)) * q11EdgeS000G021082P02AtanH5) = N3.frac (-474524479299485680849) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-474524479299485680849 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13293913295447225550640295 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G021082P02AtanDown ^ 2)) * q11EdgeS000G021082P02AtanH5)) = N3.frac (13293913295447225550640295) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13293913295447225550640295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13293913295447225550640295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G021082P02AtanDown ^ 2)) * q11EdgeS000G021082P02AtanH5)) = q11EdgeS000G021082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082P02AtanDown ^ 2) 4 1 q11EdgeS000G021082P02AtanH5 q11EdgeS000G021082P02AtanH4 q11EdgeS000G021082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_36331f5e62897307 : q11EdgeS000G021082P02AtanH3 = N3.frac (144644504084768766671008864820751178767205537281439) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G021082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P02AtanH3_exact : hsum (-q11EdgeS000G021082P02AtanDown ^ 2) 3 3 = q11EdgeS000G021082P02AtanH3 := by
  have hBridge1 : q11EdgeS000G021082P02AtanDown = N3.frac (21783582793) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21783582793 : Int) * (21783582793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (474524479299485680849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G021082P02AtanDown * q11EdgeS000G021082P02AtanDown) = N3.frac (474524479299485680849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P02AtanDown ^ 2) = (q11EdgeS000G021082P02AtanDown * q11EdgeS000G021082P02AtanDown) := pow_two q11EdgeS000G021082P02AtanDown
  have hBridge8 : (q11EdgeS000G021082P02AtanDown ^ 2) = N3.frac (474524479299485680849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082P02AtanDown ^ 2)) = N3.frac (-474524479299485680849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (474524479299485680849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082P02AtanH3 = N3.frac (144644504084768766671008864820751178767205537281439) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_36331f5e62897307
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082P02AtanH4 = N3.frac (13293913295447225550640295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_538f9b586beed3ba
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-474524479299485680849 : Int) * (13293913295447225550640295 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-6308287284374604450847659737262882675969210455 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G021082P02AtanDown ^ 2)) * q11EdgeS000G021082P02AtanH4) = N3.frac (-6308287284374604450847659737262882675969210455) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-6308287284374604450847659737262882675969210455 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144644504084768766671008864820751178767205537281439 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G021082P02AtanDown ^ 2)) * q11EdgeS000G021082P02AtanH4)) = N3.frac (144644504084768766671008864820751178767205537281439) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144644504084768766671008864820751178767205537281439 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144644504084768766671008864820751178767205537281439 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G021082P02AtanDown ^ 2)) * q11EdgeS000G021082P02AtanH4)) = q11EdgeS000G021082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082P02AtanDown ^ 2) 3 2 q11EdgeS000G021082P02AtanH4 q11EdgeS000G021082P02AtanH3 q11EdgeS000G021082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_654e1c817b6a2ad3 : q11EdgeS000G021082P02AtanH2 = N3.frac (174868832728785507751155791158062757716518261975699772725002488491222599459) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G021082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P02AtanH2_exact : hsum (-q11EdgeS000G021082P02AtanDown ^ 2) 2 4 = q11EdgeS000G021082P02AtanH2 := by
  have hBridge1 : q11EdgeS000G021082P02AtanDown = N3.frac (21783582793) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21783582793 : Int) * (21783582793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (474524479299485680849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G021082P02AtanDown * q11EdgeS000G021082P02AtanDown) = N3.frac (474524479299485680849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P02AtanDown ^ 2) = (q11EdgeS000G021082P02AtanDown * q11EdgeS000G021082P02AtanDown) := pow_two q11EdgeS000G021082P02AtanDown
  have hBridge8 : (q11EdgeS000G021082P02AtanDown ^ 2) = N3.frac (474524479299485680849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082P02AtanDown ^ 2)) = N3.frac (-474524479299485680849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (474524479299485680849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082P02AtanH2 = N3.frac (174868832728785507751155791158062757716518261975699772725002488491222599459) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_654e1c817b6a2ad3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082P02AtanH3 = N3.frac (144644504084768766671008864820751178767205537281439) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_36331f5e62897307
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-474524479299485680849 : Int) * (144644504084768766671008864820751178767205537281439 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-9805336854908175518132283097235070080528762997300825807305087349351673 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G021082P02AtanDown ^ 2)) * q11EdgeS000G021082P02AtanH3) = N3.frac (-9805336854908175518132283097235070080528762997300825807305087349351673) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-9805336854908175518132283097235070080528762997300825807305087349351673 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174868832728785507751155791158062757716518261975699772725002488491222599459 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G021082P02AtanDown ^ 2)) * q11EdgeS000G021082P02AtanH3)) = N3.frac (174868832728785507751155791158062757716518261975699772725002488491222599459) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174868832728785507751155791158062757716518261975699772725002488491222599459 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174868832728785507751155791158062757716518261975699772725002488491222599459 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G021082P02AtanDown ^ 2)) * q11EdgeS000G021082P02AtanH3)) = q11EdgeS000G021082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082P02AtanDown ^ 2) 2 3 q11EdgeS000G021082P02AtanH3 q11EdgeS000G021082P02AtanH2 q11EdgeS000G021082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b9131803d89139ed : q11EdgeS000G021082P02AtanH1 = N3.frac (352354881385153827792381163632179247313709870451719100595727580480213491923413370009968350110474349) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G021082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P02AtanH1_exact : hsum (-q11EdgeS000G021082P02AtanDown ^ 2) 1 5 = q11EdgeS000G021082P02AtanH1 := by
  have hBridge1 : q11EdgeS000G021082P02AtanDown = N3.frac (21783582793) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21783582793 : Int) * (21783582793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (474524479299485680849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G021082P02AtanDown * q11EdgeS000G021082P02AtanDown) = N3.frac (474524479299485680849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P02AtanDown ^ 2) = (q11EdgeS000G021082P02AtanDown * q11EdgeS000G021082P02AtanDown) := pow_two q11EdgeS000G021082P02AtanDown
  have hBridge8 : (q11EdgeS000G021082P02AtanDown ^ 2) = N3.frac (474524479299485680849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082P02AtanDown ^ 2)) = N3.frac (-474524479299485680849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (474524479299485680849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082P02AtanH1 = N3.frac (352354881385153827792381163632179247313709870451719100595727580480213491923413370009968350110474349) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b9131803d89139ed
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082P02AtanH2 = N3.frac (174868832728785507751155791158062757716518261975699772725002488491222599459) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_654e1c817b6a2ad3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-474524479299485680849 : Int) * (174868832728785507751155791158062757716518261975699772725002488491222599459 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-82979541796335802797417885796851595736375737128606445534284810452762830392320743820394234060691 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G021082P02AtanDown ^ 2)) * q11EdgeS000G021082P02AtanH2) = N3.frac (-82979541796335802797417885796851595736375737128606445534284810452762830392320743820394234060691) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-82979541796335802797417885796851595736375737128606445534284810452762830392320743820394234060691 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (352354881385153827792381163632179247313709870451719100595727580480213491923413370009968350110474349 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G021082P02AtanDown ^ 2)) * q11EdgeS000G021082P02AtanH2)) = N3.frac (352354881385153827792381163632179247313709870451719100595727580480213491923413370009968350110474349) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (352354881385153827792381163632179247313709870451719100595727580480213491923413370009968350110474349 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (352354881385153827792381163632179247313709870451719100595727580480213491923413370009968350110474349 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G021082P02AtanDown ^ 2)) * q11EdgeS000G021082P02AtanH2)) = q11EdgeS000G021082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082P02AtanDown ^ 2) 1 4 q11EdgeS000G021082P02AtanH2 q11EdgeS000G021082P02AtanH1 q11EdgeS000G021082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e2493cf0c2afa4a0 : q11EdgeS000G021082P02AtanH0 = N3.frac (1278046488636401829719659853319331904416832911044945024595467560585842859625332018724367276201844059198620204340733394178819) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G021082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P02AtanH0_exact : hsum (-q11EdgeS000G021082P02AtanDown ^ 2) 0 6 = q11EdgeS000G021082P02AtanH0 := by
  have hBridge1 : q11EdgeS000G021082P02AtanDown = N3.frac (21783582793) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21783582793 : Int) * (21783582793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (474524479299485680849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G021082P02AtanDown * q11EdgeS000G021082P02AtanDown) = N3.frac (474524479299485680849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P02AtanDown ^ 2) = (q11EdgeS000G021082P02AtanDown * q11EdgeS000G021082P02AtanDown) := pow_two q11EdgeS000G021082P02AtanDown
  have hBridge8 : (q11EdgeS000G021082P02AtanDown ^ 2) = N3.frac (474524479299485680849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082P02AtanDown ^ 2)) = N3.frac (-474524479299485680849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (474524479299485680849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082P02AtanH0 = N3.frac (1278046488636401829719659853319331904416832911044945024595467560585842859625332018724367276201844059198620204340733394178819) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e2493cf0c2afa4a0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082P02AtanH1 = N3.frac (352354881385153827792381163632179247313709870451719100595727580480213491923413370009968350110474349) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b9131803d89139ed
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-474524479299485680849 : Int) * (352354881385153827792381163632179247313709870451719100595727580480213491923413370009968350110474349 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-167201016617922160020136822158973376371456405520614255708820901777713273004372617307173671824167362151865785776615042301 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G021082P02AtanDown ^ 2)) * q11EdgeS000G021082P02AtanH1) = N3.frac (-167201016617922160020136822158973376371456405520614255708820901777713273004372617307173671824167362151865785776615042301) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-167201016617922160020136822158973376371456405520614255708820901777713273004372617307173671824167362151865785776615042301 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1278046488636401829719659853319331904416832911044945024595467560585842859625332018724367276201844059198620204340733394178819 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G021082P02AtanDown ^ 2)) * q11EdgeS000G021082P02AtanH1)) = N3.frac (1278046488636401829719659853319331904416832911044945024595467560585842859625332018724367276201844059198620204340733394178819) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1278046488636401829719659853319331904416832911044945024595467560585842859625332018724367276201844059198620204340733394178819 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1278046488636401829719659853319331904416832911044945024595467560585842859625332018724367276201844059198620204340733394178819 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G021082P02AtanDown ^ 2)) * q11EdgeS000G021082P02AtanH1)) = q11EdgeS000G021082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082P02AtanDown ^ 2) 0 5 q11EdgeS000G021082P02AtanH1 q11EdgeS000G021082P02AtanH0 q11EdgeS000G021082P02AtanH1_exact hBridge33
theorem q11EdgeS000G021082P02AtanP0_exact : (q11EdgeS000G021082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G021082P02AtanP0 := by
  have hBridge1 : q11EdgeS000G021082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G021082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e5f66378df18a7f0 : q11EdgeS000G021082P02AtanP1 = N3.frac (474524479299485680849) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G021082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P02AtanP1_exact : (q11EdgeS000G021082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G021082P02AtanP1 := by
  have hBridge1 : q11EdgeS000G021082P02AtanP1 = N3.frac (474524479299485680849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e5f66378df18a7f0
  have hBridge2 : q11EdgeS000G021082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G021082P02AtanDown = N3.frac (21783582793) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21783582793 : Int) * (21783582793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (474524479299485680849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G021082P02AtanDown * q11EdgeS000G021082P02AtanDown) = N3.frac (474524479299485680849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P02AtanDown ^ 2) = (q11EdgeS000G021082P02AtanDown * q11EdgeS000G021082P02AtanDown) := pow_two q11EdgeS000G021082P02AtanDown
  have hBridge10 : (q11EdgeS000G021082P02AtanDown ^ 2) = N3.frac (474524479299485680849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (474524479299485680849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (474524479299485680849 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082P02AtanP0 * (q11EdgeS000G021082P02AtanDown ^ 2)) = N3.frac (474524479299485680849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (474524479299485680849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (474524479299485680849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082P02AtanP0 * (q11EdgeS000G021082P02AtanDown ^ 2)) = q11EdgeS000G021082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P02AtanDown ^ 2) 0 q11EdgeS000G021082P02AtanP0 q11EdgeS000G021082P02AtanP1 q11EdgeS000G021082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e0f1375a3e31d54f : q11EdgeS000G021082P02AtanP2 = N3.frac (225173481454448014435355678375589085360801) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G021082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P02AtanP2_exact : (q11EdgeS000G021082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G021082P02AtanP2 := by
  have hBridge1 : q11EdgeS000G021082P02AtanP2 = N3.frac (225173481454448014435355678375589085360801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e0f1375a3e31d54f
  have hBridge2 : q11EdgeS000G021082P02AtanP1 = N3.frac (474524479299485680849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e5f66378df18a7f0
  have hBridge3 : q11EdgeS000G021082P02AtanDown = N3.frac (21783582793) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21783582793 : Int) * (21783582793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (474524479299485680849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G021082P02AtanDown * q11EdgeS000G021082P02AtanDown) = N3.frac (474524479299485680849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P02AtanDown ^ 2) = (q11EdgeS000G021082P02AtanDown * q11EdgeS000G021082P02AtanDown) := pow_two q11EdgeS000G021082P02AtanDown
  have hBridge10 : (q11EdgeS000G021082P02AtanDown ^ 2) = N3.frac (474524479299485680849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (474524479299485680849 : Int) * (474524479299485680849 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (225173481454448014435355678375589085360801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082P02AtanP1 * (q11EdgeS000G021082P02AtanDown ^ 2)) = N3.frac (225173481454448014435355678375589085360801) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (225173481454448014435355678375589085360801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (225173481454448014435355678375589085360801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082P02AtanP1 * (q11EdgeS000G021082P02AtanDown ^ 2)) = q11EdgeS000G021082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P02AtanDown ^ 2) 1 q11EdgeS000G021082P02AtanP1 q11EdgeS000G021082P02AtanP2 q11EdgeS000G021082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_73e7429d5a10e78b : q11EdgeS000G021082P02AtanP3 = N3.frac (106850329039224339685046670843516652684712185118411666301000049) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G021082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P02AtanP3_exact : (q11EdgeS000G021082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G021082P02AtanP3 := by
  have hBridge1 : q11EdgeS000G021082P02AtanP3 = N3.frac (106850329039224339685046670843516652684712185118411666301000049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_73e7429d5a10e78b
  have hBridge2 : q11EdgeS000G021082P02AtanP2 = N3.frac (225173481454448014435355678375589085360801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e0f1375a3e31d54f
  have hBridge3 : q11EdgeS000G021082P02AtanDown = N3.frac (21783582793) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21783582793 : Int) * (21783582793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (474524479299485680849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G021082P02AtanDown * q11EdgeS000G021082P02AtanDown) = N3.frac (474524479299485680849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P02AtanDown ^ 2) = (q11EdgeS000G021082P02AtanDown * q11EdgeS000G021082P02AtanDown) := pow_two q11EdgeS000G021082P02AtanDown
  have hBridge10 : (q11EdgeS000G021082P02AtanDown ^ 2) = N3.frac (474524479299485680849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (225173481454448014435355678375589085360801 : Int) * (474524479299485680849 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (106850329039224339685046670843516652684712185118411666301000049 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082P02AtanP2 * (q11EdgeS000G021082P02AtanDown ^ 2)) = N3.frac (106850329039224339685046670843516652684712185118411666301000049) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (106850329039224339685046670843516652684712185118411666301000049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (106850329039224339685046670843516652684712185118411666301000049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082P02AtanP2 * (q11EdgeS000G021082P02AtanDown ^ 2)) = q11EdgeS000G021082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P02AtanDown ^ 2) 2 q11EdgeS000G021082P02AtanP2 q11EdgeS000G021082P02AtanP3 q11EdgeS000G021082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_79005b310698cb53 : q11EdgeS000G021082P02AtanP4 = N3.frac (50703096750316643894417572970132882584948382775016341752797948998319060044347361601) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G021082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P02AtanP4_exact : (q11EdgeS000G021082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G021082P02AtanP4 := by
  have hBridge1 : q11EdgeS000G021082P02AtanP4 = N3.frac (50703096750316643894417572970132882584948382775016341752797948998319060044347361601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_79005b310698cb53
  have hBridge2 : q11EdgeS000G021082P02AtanP3 = N3.frac (106850329039224339685046670843516652684712185118411666301000049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_73e7429d5a10e78b
  have hBridge3 : q11EdgeS000G021082P02AtanDown = N3.frac (21783582793) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21783582793 : Int) * (21783582793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (474524479299485680849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G021082P02AtanDown * q11EdgeS000G021082P02AtanDown) = N3.frac (474524479299485680849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P02AtanDown ^ 2) = (q11EdgeS000G021082P02AtanDown * q11EdgeS000G021082P02AtanDown) := pow_two q11EdgeS000G021082P02AtanDown
  have hBridge10 : (q11EdgeS000G021082P02AtanDown ^ 2) = N3.frac (474524479299485680849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (106850329039224339685046670843516652684712185118411666301000049 : Int) * (474524479299485680849 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (50703096750316643894417572970132882584948382775016341752797948998319060044347361601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082P02AtanP3 * (q11EdgeS000G021082P02AtanDown ^ 2)) = N3.frac (50703096750316643894417572970132882584948382775016341752797948998319060044347361601) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (50703096750316643894417572970132882584948382775016341752797948998319060044347361601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (50703096750316643894417572970132882584948382775016341752797948998319060044347361601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082P02AtanP3 * (q11EdgeS000G021082P02AtanDown ^ 2)) = q11EdgeS000G021082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P02AtanDown ^ 2) 3 q11EdgeS000G021082P02AtanP3 q11EdgeS000G021082P02AtanP4 q11EdgeS000G021082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_dea7ba769f0d82ba : q11EdgeS000G021082P02AtanP5 = N3.frac (24059860584315449980448329275153114380661190061163445281629626637633883649806009912654212601932283679249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G021082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P02AtanP5_exact : (q11EdgeS000G021082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G021082P02AtanP5 := by
  have hBridge1 : q11EdgeS000G021082P02AtanP5 = N3.frac (24059860584315449980448329275153114380661190061163445281629626637633883649806009912654212601932283679249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dea7ba769f0d82ba
  have hBridge2 : q11EdgeS000G021082P02AtanP4 = N3.frac (50703096750316643894417572970132882584948382775016341752797948998319060044347361601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_79005b310698cb53
  have hBridge3 : q11EdgeS000G021082P02AtanDown = N3.frac (21783582793) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21783582793 : Int) * (21783582793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (474524479299485680849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G021082P02AtanDown * q11EdgeS000G021082P02AtanDown) = N3.frac (474524479299485680849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P02AtanDown ^ 2) = (q11EdgeS000G021082P02AtanDown * q11EdgeS000G021082P02AtanDown) := pow_two q11EdgeS000G021082P02AtanDown
  have hBridge10 : (q11EdgeS000G021082P02AtanDown ^ 2) = N3.frac (474524479299485680849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (50703096750316643894417572970132882584948382775016341752797948998319060044347361601 : Int) * (474524479299485680849 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (24059860584315449980448329275153114380661190061163445281629626637633883649806009912654212601932283679249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082P02AtanP4 * (q11EdgeS000G021082P02AtanDown ^ 2)) = N3.frac (24059860584315449980448329275153114380661190061163445281629626637633883649806009912654212601932283679249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24059860584315449980448329275153114380661190061163445281629626637633883649806009912654212601932283679249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (24059860584315449980448329275153114380661190061163445281629626637633883649806009912654212601932283679249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082P02AtanP4 * (q11EdgeS000G021082P02AtanDown ^ 2)) = q11EdgeS000G021082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P02AtanDown ^ 2) 4 q11EdgeS000G021082P02AtanP4 q11EdgeS000G021082P02AtanP5 q11EdgeS000G021082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_fb175b870169a62d : q11EdgeS000G021082P02AtanP6 = N3.frac (11416992815790508201848535143696850877944428008308651470368433214427145717492265556125277707550441187973520626944297498002401) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G021082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P02AtanP6_exact : (q11EdgeS000G021082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G021082P02AtanP6 := by
  have hBridge1 : q11EdgeS000G021082P02AtanP6 = N3.frac (11416992815790508201848535143696850877944428008308651470368433214427145717492265556125277707550441187973520626944297498002401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fb175b870169a62d
  have hBridge2 : q11EdgeS000G021082P02AtanP5 = N3.frac (24059860584315449980448329275153114380661190061163445281629626637633883649806009912654212601932283679249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dea7ba769f0d82ba
  have hBridge3 : q11EdgeS000G021082P02AtanDown = N3.frac (21783582793) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21783582793 : Int) * (21783582793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (474524479299485680849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G021082P02AtanDown * q11EdgeS000G021082P02AtanDown) = N3.frac (474524479299485680849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P02AtanDown ^ 2) = (q11EdgeS000G021082P02AtanDown * q11EdgeS000G021082P02AtanDown) := pow_two q11EdgeS000G021082P02AtanDown
  have hBridge10 : (q11EdgeS000G021082P02AtanDown ^ 2) = N3.frac (474524479299485680849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24059860584315449980448329275153114380661190061163445281629626637633883649806009912654212601932283679249 : Int) * (474524479299485680849 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (11416992815790508201848535143696850877944428008308651470368433214427145717492265556125277707550441187973520626944297498002401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082P02AtanP5 * (q11EdgeS000G021082P02AtanDown ^ 2)) = N3.frac (11416992815790508201848535143696850877944428008308651470368433214427145717492265556125277707550441187973520626944297498002401) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11416992815790508201848535143696850877944428008308651470368433214427145717492265556125277707550441187973520626944297498002401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (11416992815790508201848535143696850877944428008308651470368433214427145717492265556125277707550441187973520626944297498002401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082P02AtanP5 * (q11EdgeS000G021082P02AtanDown ^ 2)) = q11EdgeS000G021082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P02AtanDown ^ 2) 5 q11EdgeS000G021082P02AtanP5 q11EdgeS000G021082P02AtanP6 q11EdgeS000G021082P02AtanP5_exact hBridge19
def q11EdgeS000G021082P02AtanSeries : QI := ⟨((437541214080957579096869127099554056433602972823264284279418543380746177750036484400227073536030745274100051959804977739271358229354995195677960143681796395961 : Rat) / (6435 * 2 ^ 520)), ((437541214101046031018398753086661994753148925990495518925628779149845152190416673971161028503800546520841829997688780895111089325531249946609668733381096811591 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS000G021082P02AtanShifted : QI := ⟨((437541214080957579096869127099554056433602972823264284279418543380746177750036484400227073536030745274100051959804977739271358229354995195677960143681796395961 : Rat) / (6435 * 2 ^ 520)), ((437541214101046031018398753086661994753148925990495518925628779149845152190416673971161028503800546520841829997688780895111089325531249946609668733381096811591 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS000G021082P02AtanPositive : QI := ⟨((653408077305152397350051237508826246426337996731026157900014580197148312119976753461181337363725299750952158205826423091826377522660178231129577546606918768258371167674874901 : Rat) / (122737884521484375 * 2 ^ 520)), ((653408077305535554165236156071609661688737999826127574450250944107063366445347801825259503961676799556121520393345972524753260943712857351281171872085372250370584010237232107 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS000G021082P02AtanValue : QI := ⟨((1705328092859 : Rat) / 1099511627776), ((1705328092861 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_7eae5237b84615e1 : q11EdgeS000G021082P02AtanSeries.lo = N3.frac (437541214080957579096869127099554056433602972823264284279418543380746177750036484400227073536030745274100051959804977739271358229354995195677960143681796395961) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G021082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_43e935f9039b3c8c : q11EdgeS000G021082P02AtanSeries.hi = N3.frac (437541214101046031018398753086661994753148925990495518925628779149845152190416673971161028503800546520841829997688780895111089325531249946609668733381096811591) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G021082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P02AtanSeries_exact : atser q11EdgeS000G021082P02AtanRatio = q11EdgeS000G021082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G021082P02AtanRatio q11EdgeS000G021082P02AtanDown q11EdgeS000G021082P02AtanUp q11EdgeS000G021082P02AtanH0 q11EdgeS000G021082P02AtanP6 q11EdgeS000G021082P02AtanSeries
    q11EdgeS000G021082P02AtanDown_exact q11EdgeS000G021082P02AtanUp_exact q11EdgeS000G021082P02AtanH0_exact q11EdgeS000G021082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082P02AtanDown = N3.frac (21783582793) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G021082P02AtanUp = N3.frac (10891791397) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G021082P02AtanH0 = N3.frac (1278046488636401829719659853319331904416832911044945024595467560585842859625332018724367276201844059198620204340733394178819) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e2493cf0c2afa4a0
  have hBridge7 : q11EdgeS000G021082P02AtanP6 = N3.frac (11416992815790508201848535143696850877944428008308651470368433214427145717492265556125277707550441187973520626944297498002401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fb175b870169a62d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (21783582793 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21783582793 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G021082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (21783582793 : Int) * (1278046488636401829719659853319331904416832911044945024595467560585842859625332018724367276201844059198620204340733394178819 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (27840431498513992931314898394579902407310442100594764087408788938567451516336296989996080807682768642828336452618943874434207933461467 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G021082P02AtanDown * q11EdgeS000G021082P02AtanH0) = N3.frac (27840431498513992931314898394579902407310442100594764087408788938567451516336296989996080807682768642828336452618943874434207933461467) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (21783582793 : Int) * (11416992815790508201848535143696850877944428008308651470368433214427145717492265556125277707550441187973520626944297498002401 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (248703008249858733158513120948490503193077185172019601202951951140164850803668155078997175222542276841898462468734371146958054296285993 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G021082P02AtanDown * q11EdgeS000G021082P02AtanP6) = N3.frac (248703008249858733158513120948490503193077185172019601202951951140164850803668155078997175222542276841898462468734371146958054296285993) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (248703008249858733158513120948490503193077185172019601202951951140164850803668155078997175222542276841898462468734371146958054296285993 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (248703008249858733158513120948490503193077185172019601202951951140164850803668155078997175222542276841898462468734371146958054296285993 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G021082P02AtanDown * q11EdgeS000G021082P02AtanP6) / (13 : Rat)) = N3.frac (248703008249858733158513120948490503193077185172019601202951951140164850803668155078997175222542276841898462468734371146958054296285993) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((27840431498513992931314898394579902407310442100594764087408788938567451516336296989996080807682768642828336452618943874434207933461467 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (248703008249858733158513120948490503193077185172019601202951951140164850803668155078997175222542276841898462468734371146958054296285993 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (437541214080957579096869127099554056433602972823264284279418543380746177750036484400227073536030745274100051959804977739271358229354995195677960143681796395961 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G021082P02AtanDown * q11EdgeS000G021082P02AtanH0) - ((q11EdgeS000G021082P02AtanDown * q11EdgeS000G021082P02AtanP6) / (13 : Rat))) = N3.frac (437541214080957579096869127099554056433602972823264284279418543380746177750036484400227073536030745274100051959804977739271358229354995195677960143681796395961) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((27840431498513992931314898394579902407310442100594764087408788938567451516336296989996080807682768642828336452618943874434207933461467 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (248703008249858733158513120948490503193077185172019601202951951140164850803668155078997175222542276841898462468734371146958054296285993 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (437541214080957579097115343077721416579429900813003289877579689794066477155227406831855836738326376747628259163275294593344837707199042223113448617435119529031 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G021082P02AtanDown * q11EdgeS000G021082P02AtanH0) + ((q11EdgeS000G021082P02AtanDown * q11EdgeS000G021082P02AtanP6) / (13 : Rat))) = N3.frac (437541214080957579097115343077721416579429900813003289877579689794066477155227406831855836738326376747628259163275294593344837707199042223113448617435119529031) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((10891791397 : Int) * 1099511627776 - (21783582793 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G021082P02AtanUp - q11EdgeS000G021082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((437541214080957579097115343077721416579429900813003289877579689794066477155227406831855836738326376747628259163275294593344837707199042223113448617435119529031 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (437541214101046031018398753086661994753148925990495518925628779149845152190416673971161028503800546520841829997688780895111089325531249946609668733381096811591 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G021082P02AtanDown * q11EdgeS000G021082P02AtanH0) + ((q11EdgeS000G021082P02AtanDown * q11EdgeS000G021082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G021082P02AtanUp - q11EdgeS000G021082P02AtanDown)) = N3.frac (437541214101046031018398753086661994753148925990495518925628779149845152190416673971161028503800546520841829997688780895111089325531249946609668733381096811591) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G021082P02AtanSeries.lo = N3.frac (437541214080957579096869127099554056433602972823264284279418543380746177750036484400227073536030745274100051959804977739271358229354995195677960143681796395961) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7eae5237b84615e1
  have hBridge52 : q11EdgeS000G021082P02AtanSeries.hi = N3.frac (437541214101046031018398753086661994753148925990495518925628779149845152190416673971161028503800546520841829997688780895111089325531249946609668733381096811591) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_43e935f9039b3c8c
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (437541214080957579096869127099554056433602972823264284279418543380746177750036484400227073536030745274100051959804977739271358229354995195677960143681796395961 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (437541214080957579096869127099554056433602972823264284279418543380746177750036484400227073536030745274100051959804977739271358229354995195677960143681796395961 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G021082P02AtanDown * q11EdgeS000G021082P02AtanH0) - ((q11EdgeS000G021082P02AtanDown * q11EdgeS000G021082P02AtanP6) / (13 : Rat))) = q11EdgeS000G021082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (437541214101046031018398753086661994753148925990495518925628779149845152190416673971161028503800546520841829997688780895111089325531249946609668733381096811591 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (437541214101046031018398753086661994753148925990495518925628779149845152190416673971161028503800546520841829997688780895111089325531249946609668733381096811591 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G021082P02AtanDown * q11EdgeS000G021082P02AtanH0) + ((q11EdgeS000G021082P02AtanDown * q11EdgeS000G021082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G021082P02AtanUp - q11EdgeS000G021082P02AtanDown)) = q11EdgeS000G021082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_dda8c40edb93fc36 : q11EdgeS000G021082P02AtanShifted.lo = N3.frac (437541214080957579096869127099554056433602972823264284279418543380746177750036484400227073536030745274100051959804977739271358229354995195677960143681796395961) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G021082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3f3f9f3419145c9f : q11EdgeS000G021082P02AtanShifted.hi = N3.frac (437541214101046031018398753086661994753148925990495518925628779149845152190416673971161028503800546520841829997688780895111089325531249946609668733381096811591) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G021082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P02AtanShifted_exact : atanS q11EdgeS000G021082P02AtanReduced = q11EdgeS000G021082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G021082P02AtanReduced q11EdgeS000G021082P02AtanRatio q11EdgeS000G021082P02AtanIndex q11EdgeS000G021082P02AtanSeries q11EdgeS000G021082P02AtanShifted
    q11EdgeS000G021082P02AtanIndex_exact q11EdgeS000G021082P02AtanRatio_exact q11EdgeS000G021082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082P02AtanSeries.lo = N3.frac (437541214080957579096869127099554056433602972823264284279418543380746177750036484400227073536030745274100051959804977739271358229354995195677960143681796395961) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7eae5237b84615e1
  have hBridge5 : q11EdgeS000G021082P02AtanSeries.hi = N3.frac (437541214101046031018398753086661994753148925990495518925628779149845152190416673971161028503800546520841829997688780895111089325531249946609668733381096811591) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_43e935f9039b3c8c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (437541214080957579096869127099554056433602972823264284279418543380746177750036484400227073536030745274100051959804977739271358229354995195677960143681796395961 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (437541214080957579096869127099554056433602972823264284279418543380746177750036484400227073536030745274100051959804977739271358229354995195677960143681796395961 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G021082P02AtanSeries.lo) = N3.frac (437541214080957579096869127099554056433602972823264284279418543380746177750036484400227073536030745274100051959804977739271358229354995195677960143681796395961) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (437541214101046031018398753086661994753148925990495518925628779149845152190416673971161028503800546520841829997688780895111089325531249946609668733381096811591 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (437541214101046031018398753086661994753148925990495518925628779149845152190416673971161028503800546520841829997688780895111089325531249946609668733381096811591 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G021082P02AtanSeries.hi) = N3.frac (437541214101046031018398753086661994753148925990495518925628779149845152190416673971161028503800546520841829997688780895111089325531249946609668733381096811591) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G021082P02AtanShifted.lo = N3.frac (437541214080957579096869127099554056433602972823264284279418543380746177750036484400227073536030745274100051959804977739271358229354995195677960143681796395961) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dda8c40edb93fc36
  have hBridge17 : q11EdgeS000G021082P02AtanShifted.hi = N3.frac (437541214101046031018398753086661994753148925990495518925628779149845152190416673971161028503800546520841829997688780895111089325531249946609668733381096811591) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f3f9f3419145c9f
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (437541214080957579096869127099554056433602972823264284279418543380746177750036484400227073536030745274100051959804977739271358229354995195677960143681796395961 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (437541214080957579096869127099554056433602972823264284279418543380746177750036484400227073536030745274100051959804977739271358229354995195677960143681796395961 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G021082P02AtanSeries.lo) = q11EdgeS000G021082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (437541214101046031018398753086661994753148925990495518925628779149845152190416673971161028503800546520841829997688780895111089325531249946609668733381096811591 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (437541214101046031018398753086661994753148925990495518925628779149845152190416673971161028503800546520841829997688780895111089325531249946609668733381096811591 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G021082P02AtanSeries.hi) = q11EdgeS000G021082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G021082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d6b0cf4596b27791 : q11EdgeS000G021082P02AtanPositive.lo = N3.frac (653408077305152397350051237508826246426337996731026157900014580197148312119976753461181337363725299750952158205826423091826377522660178231129577546606918768258371167674874901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G021082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d1ff5075da40b5e8 : q11EdgeS000G021082P02AtanPositive.hi = N3.frac (653408077305535554165236156071609661688737999826127574450250944107063366445347801825259503961676799556121520393345972524753260943712857351281171872085372250370584010237232107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G021082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P02AtanPositive_exact : atanP q11EdgeS000G021082P02AtanMagnitude = q11EdgeS000G021082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G021082P02AtanMagnitude q11EdgeS000G021082P02AtanReduced q11EdgeS000G021082P02AtanShifted q11EdgeS000G021082P02AtanPositive
    q11EdgeS000G021082P02AtanReduced_exact q11EdgeS000G021082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082P02AtanMagnitude = N3.frac (595694737252422405941) (11801935787500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11801935787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11801935787499999999 rfl
  have hInt7 : (1 : Int) * 11801935787500000000 < (595694737252422405941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 583892801464922405940 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G021082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G021082P02AtanShifted.lo = N3.frac (437541214080957579096869127099554056433602972823264284279418543380746177750036484400227073536030745274100051959804977739271358229354995195677960143681796395961) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dda8c40edb93fc36
  have hBridge24 : q11EdgeS000G021082P02AtanShifted.hi = N3.frac (437541214101046031018398753086661994753148925990495518925628779149845152190416673971161028503800546520841829997688780895111089325531249946609668733381096811591) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f3f9f3419145c9f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (437541214101046031018398753086661994753148925990495518925628779149845152190416673971161028503800546520841829997688780895111089325531249946609668733381096811591 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (653408077305152397350051237508826246426337996731026157900014580197148312119976753461181337363725299750952158205826423091826377522660178231129577546606918768258371167674874901 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G021082P02AtanShifted.hi) = N3.frac (653408077305152397350051237508826246426337996731026157900014580197148312119976753461181337363725299750952158205826423091826377522660178231129577546606918768258371167674874901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (437541214080957579096869127099554056433602972823264284279418543380746177750036484400227073536030745274100051959804977739271358229354995195677960143681796395961 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (653408077305535554165236156071609661688737999826127574450250944107063366445347801825259503961676799556121520393345972524753260943712857351281171872085372250370584010237232107 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G021082P02AtanShifted.lo) = N3.frac (653408077305535554165236156071609661688737999826127574450250944107063366445347801825259503961676799556121520393345972524753260943712857351281171872085372250370584010237232107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G021082P02AtanPositive.lo = N3.frac (653408077305152397350051237508826246426337996731026157900014580197148312119976753461181337363725299750952158205826423091826377522660178231129577546606918768258371167674874901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d6b0cf4596b27791
  have hBridge46 : q11EdgeS000G021082P02AtanPositive.hi = N3.frac (653408077305535554165236156071609661688737999826127574450250944107063366445347801825259503961676799556121520393345972524753260943712857351281171872085372250370584010237232107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d1ff5075da40b5e8
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (653408077305152397350051237508826246426337996731026157900014580197148312119976753461181337363725299750952158205826423091826377522660178231129577546606918768258371167674874901 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (653408077305152397350051237508826246426337996731026157900014580197148312119976753461181337363725299750952158205826423091826377522660178231129577546606918768258371167674874901 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G021082P02AtanShifted.hi) = q11EdgeS000G021082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (653408077305535554165236156071609661688737999826127574450250944107063366445347801825259503961676799556121520393345972524753260943712857351281171872085372250370584010237232107 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (653408077305535554165236156071609661688737999826127574450250944107063366445347801825259503961676799556121520393345972524753260943712857351281171872085372250370584010237232107 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G021082P02AtanShifted.lo) = q11EdgeS000G021082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G021082P02AtanValue_exact : atanI q11EdgeS000G021082P02AtanArgument = q11EdgeS000G021082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G021082P02AtanArgument q11EdgeS000G021082P02AtanMagnitude q11EdgeS000G021082P02AtanPositive q11EdgeS000G021082P02AtanValue
    q11EdgeS000G021082P02AtanMagnitude_exact q11EdgeS000G021082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082P02AtanArgument = N3.frac (595694737252422405941) (11801935787500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11801935787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11801935787499999999 rfl
  have hInt7 : (0 : Int) * 11801935787500000000 ≤ (595694737252422405941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 595694737252422405941 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G021082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G021082P02AtanPositive.lo = N3.frac (653408077305152397350051237508826246426337996731026157900014580197148312119976753461181337363725299750952158205826423091826377522660178231129577546606918768258371167674874901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d6b0cf4596b27791
  have hBridge10 : q11EdgeS000G021082P02AtanPositive.hi = N3.frac (653408077305535554165236156071609661688737999826127574450250944107063366445347801825259503961676799556121520393345972524753260943712857351281171872085372250370584010237232107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d1ff5075da40b5e8
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1705328092859 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (653408077305152397350051237508826246426337996731026157900014580197148312119976753461181337363725299750952158205826423091826377522660178231129577546606918768258371167674874901 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 92736648717596204627302440076839552743261635483996647934326875328575912641758949688689575016574617046630489069413937031820574412161183059765603403814462308587535535676850176 rfl
  have hInt13 : (653408077305152397350051237508826246426337996731026157900014580197148312119976753461181337363725299750952158205826423091826377522660178231129577546606918768258371167674874901 : Int) * 1099511627776 < ((1705328092859 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 328548722518637254043395073904872458147020195841745790472172723745396506955522665524787285865769247978688627177803044107065686505294267026197778096938228891412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS000G021082P02AtanPositive.lo) = N3.frac (1705328092859) 1099511627776 := root129_rdn_cert (1705328092859 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1705328092861 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (653408077305535554165236156071609661688737999826127574450250944107063366445347801825259503961676799556121520393345972524753260943712857351281171872085372250370584010237232107 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 92736651038800549368596294593117113375376447112065169666028483430794415015684176290578412016543030184635321641732278165153120338392693662221360035356212323696921888300204031 rfl
  have hInt17 : (653408077305535554165236156071609661688737999826127574450250944107063366445347801825259503961676799556121520393345972524753260943712857351281171872085372250370584010237232107 : Int) * 1099511627776 ≤ (1705328092861 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 328548720197432909302101219388594897514905384213677268740471115643178004581597438922898448865800834840683794605484702973733140579062756423742021465396478876303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS000G021082P02AtanPositive.hi) = N3.frac (1705328092861) 1099511627776 := root129_rup_cert (1705328092861 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G021082P02AtanValue.lo = N3.frac (1705328092859) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G021082P02AtanValue.hi = N3.frac (1705328092861) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1705328092859 : Int) * 1099511627776 = (1705328092859 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G021082P02AtanPositive.lo) = q11EdgeS000G021082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1705328092861 : Int) * 1099511627776 = (1705328092861 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G021082P02AtanPositive.hi) = q11EdgeS000G021082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G021082P02 : EV := ⟨⟨((-339680098169 : Rat) / 549755813888), ((-42460012271 : Rat) / 68719476736)⟩, ⟨((1418475902557 : Rat) / 2199023255552), ((1418475902559 : Rat) / 2199023255552)⟩, ⟨((1705328092859 : Rat) / 1099511627776), ((1705328092861 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G021082P02AtU_exact : edge q11EdgeS000G021082P02U q11EdgeS000G021082Y = q11EdgeS000G021082P02 := by
  refine q11Edge082_exact q11EdgeS000G021082P02U q11EdgeS000G021082Y q11EdgeS000G021082P02LogArgument q11EdgeS000G021082P02AtanArgument q11EdgeS000G021082P02LogValue q11EdgeS000G021082P02AtanValue q11EdgeS000G021082P02
    q11EdgeS000G021082P02LogArgument_exact q11EdgeS000G021082P02AtanArgument_exact q11EdgeS000G021082P02LogValue_exact q11EdgeS000G021082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082P02U = N3.frac (595694737252422405941) (312584993459824045000) := rfl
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
  have hInt18 : (0 : Int) * 312584993459824045000 ≤ (595694737252422405941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 595694737252422405941 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G021082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62516998691964809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62516998691964808 rfl
  have hInt22 : (0 : Int) * 62516998691964809 ≤ (2360387157500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2360387157500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G021082P02LogValue.lo = N3.frac (1418475902557) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G021082P02LogValue.hi = N3.frac (1418475902559) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1418475902557 : Int) * (2199023255552 : Int) = (1418475902557 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P02LogValue.lo) = N3.frac (1418475902557) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1418475902559 : Int) * (2199023255552 : Int) = (1418475902559 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P02LogValue.hi) = N3.frac (1418475902559) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G021082P02AtanValue.lo = N3.frac (1705328092859) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G021082P02AtanValue.hi = N3.frac (1705328092861) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1418475902557 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-780547352995 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P02LogValue.lo) - (1 : Rat)) = N3.frac (-780547352995) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (137476333990944579910597869568000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (595694737252422405941 : Int) * (-780547352995 : Int) * (137476333990944579910597869568000 : Int) = (-92993590071086065621775382428659 : Int) * 312584993459824045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G021082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P02LogValue.lo) - (1 : Rat))) = N3.frac (-92993590071086065621775382428659) (137476333990944579910597869568000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62516998691964809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2148067718608509061103091712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2360387157500000 : Int) * (1705328092859 : Int) * (2148067718608509061103091712 : Int) = (125788579053385970571640625 : Int) * 62516998691964809 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G021082Y * q11EdgeS000G021082P02AtanValue.lo) = N3.frac (125788579053385970571640625) (2148067718608509061103091712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (137476333990944579910597869568000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2148067718608509061103091712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (137476333990944579910597869568000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-92993590071086065621775382428659 : Int) * 2148067718608509061103091712 + (125788579053385970571640625 : Int) * 137476333990944579910597869568000) * (137476333990944579910597869568000 : Int) = (-84943121011669363505190382428659 : Int) * 137476333990944579910597869568000 * 2148067718608509061103091712 := rfl
  have hBridge57 : ((q11EdgeS000G021082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082P02AtanValue.lo)) = N3.frac (-84943121011669363505190382428659) (137476333990944579910597869568000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1418475902559 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-780547352993 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P02LogValue.hi) - (1 : Rat)) = N3.frac (-780547352993) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (687381669954722899552989347840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (595694737252422405941 : Int) * (-780547352993 : Int) * (687381669954722899552989347840000 : Int) = (-464967950354238938634372067331413 : Int) * 312584993459824045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G021082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P02LogValue.hi) - (1 : Rat))) = N3.frac (-464967950354238938634372067331413) (687381669954722899552989347840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62516998691964809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2148067718608509061103091712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2360387157500000 : Int) * (1705328092861 : Int) * (2148067718608509061103091712 : Int) = (125788579053533494768984375 : Int) * 62516998691964809 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G021082Y * q11EdgeS000G021082P02AtanValue.hi) = N3.frac (125788579053533494768984375) (2148067718608509061103091712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (687381669954722899552989347840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2148067718608509061103091712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (687381669954722899552989347840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-464967950354238938634372067331413 : Int) * 2148067718608509061103091712 + (125788579053533494768984375 : Int) * 687381669954722899552989347840000) * (687381669954722899552989347840000 : Int) = (-424715605057108220308297067331413 : Int) * 687381669954722899552989347840000 * 2148067718608509061103091712 := rfl
  have hBridge77 : ((q11EdgeS000G021082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082P02AtanValue.hi)) = N3.frac (-424715605057108220308297067331413) (687381669954722899552989347840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (137476333990944579910597869568000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-679360196338 : Int) * 137476333990944579910597869568000 ≤ (-84943121011669363505190382428659 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2243163438972747766189959151616 rfl
  have hInt80 : (-84943121011669363505190382428659 : Int) * 1099511627776 < ((-679360196338 : Int)+1) * 137476333990944579910597869568000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 135233170551971832144407910416383 rfl
  have hBridge81 : (rdn ((q11EdgeS000G021082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082P02AtanValue.lo))) = N3.frac (-679360196338) 1099511627776 := root129_rdn_cert (-679360196338 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (687381669954722899552989347840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-679360196336 : Int)-1) * 687381669954722899552989347840000 < (-424715605057108220308297067331413 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 685686190182643823723006773952511 rfl
  have hInt84 : (-424715605057108220308297067331413 : Int) * 1099511627776 ≤ (-679360196336 : Int) * 687381669954722899552989347840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1695479772079075829982573887488 rfl
  have hBridge85 : (rup ((q11EdgeS000G021082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082P02AtanValue.hi))) = N3.frac (-679360196336) 1099511627776 := root129_rup_cert (-679360196336 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G021082P02.g.lo = N3.frac (-339680098169) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-679360196338 : Int) * 549755813888 = (-339680098169 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G021082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082P02AtanValue.lo))) = q11EdgeS000G021082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G021082P02.g.hi = N3.frac (-42460012271) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-679360196336 : Int) * 68719476736 = (-42460012271 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G021082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082P02AtanValue.hi))) = q11EdgeS000G021082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G021082P02.l.lo = N3.frac (1418475902557) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1418475902557 : Int) * 2199023255552 = (1418475902557 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P02LogValue.lo) = q11EdgeS000G021082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G021082P02.l.hi = N3.frac (1418475902559) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1418475902559 : Int) * 2199023255552 = (1418475902559 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P02LogValue.hi) = q11EdgeS000G021082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G021082P02.a.lo = N3.frac (1705328092859) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1705328092859 : Int) * 1099511627776 = (1705328092859 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G021082P02AtanValue.lo = q11EdgeS000G021082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G021082P02.a.hi = N3.frac (1705328092861) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1705328092861 : Int) * 1099511627776 = (1705328092861 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G021082P02AtanValue.hi = q11EdgeS000G021082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G021082P02_exact : edge (q11EdgeS000G021082X - pinnedEdge 2) q11EdgeS000G021082Y = q11EdgeS000G021082P02 := by
  rw [q11EdgeS000G021082P02U_exact]
  exact q11EdgeS000G021082P02AtU_exact

end Li2Lean.P0.Q11Data
end
