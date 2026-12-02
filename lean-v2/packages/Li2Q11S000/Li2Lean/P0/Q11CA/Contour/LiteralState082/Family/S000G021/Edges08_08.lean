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
def q11EdgeS000G021082P08U : Rat := ((361255992157554372191 : Rat) / 312584993459824045000)
def q11EdgeS000G021082P08LogArgument : Rat := ((130645177558071259309573467140500154140481 : Rat) / 97709378136278240986551522360162025000000)
def q11EdgeS000G021082P08AtanArgument : Rat := ((361255992157554372191 : Rat) / 11801935787500000000)
theorem q11EdgeS000G021082P08U_exact : q11EdgeS000G021082X - pinnedEdge 8 = q11EdgeS000G021082P08U := by
  have hBridge1 : q11EdgeS000G021082X = N3.frac (751987233982334428441) (312584993459824045000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751987233982334428441 : Int) * 32 - (40 : Int) * 312584993459824045000) * (312584993459824045000 : Int) = (361255992157554372191 : Int) * 312584993459824045000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G021082X - pinnedEdge 8) = N3.frac (361255992157554372191) (312584993459824045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G021082P08U = N3.frac (361255992157554372191) (312584993459824045000) := rfl
  have hInt9 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (361255992157554372191 : Int) * 312584993459824045000 = (361255992157554372191 : Int) * 312584993459824045000 := rfl
  have hBridge12 : (q11EdgeS000G021082X - pinnedEdge 8) = q11EdgeS000G021082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G021082P08LogArgument_exact : q11EdgeS000G021082P08U ^ 2 + q11EdgeS000G021082Y ^ 2 = q11EdgeS000G021082P08LogArgument := by
  have hBridge1 : q11EdgeS000G021082P08U = N3.frac (361255992157554372191) (312584993459824045000) := rfl
  have hInt2 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97709378136278240986551522360162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (361255992157554372191 : Int) * (361255992157554372191 : Int) * (97709378136278240986551522360162025000000 : Int) = (130505891869738986064417217140500154140481 : Int) * 312584993459824045000 * 312584993459824045000 := rfl
  have hBridge6 : (q11EdgeS000G021082P08U * q11EdgeS000G021082P08U) = N3.frac (130505891869738986064417217140500154140481) (97709378136278240986551522360162025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P08U ^ 2) = (q11EdgeS000G021082P08U * q11EdgeS000G021082P08U) := pow_two q11EdgeS000G021082P08U
  have hBridge8 : (q11EdgeS000G021082P08U ^ 2) = N3.frac (130505891869738986064417217140500154140481) (97709378136278240986551522360162025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((130505891869738986064417217140500154140481 : Int) * 3908375125451129639462060894406481 + (5571427533290929806250000000000 : Int) * 97709378136278240986551522360162025000000) * (97709378136278240986551522360162025000000 : Int) = (130645177558071259309573467140500154140481 : Int) * 97709378136278240986551522360162025000000 * 3908375125451129639462060894406481 := rfl
  have hBridge21 : ((q11EdgeS000G021082P08U ^ 2) + (q11EdgeS000G021082Y ^ 2)) = N3.frac (130645177558071259309573467140500154140481) (97709378136278240986551522360162025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G021082P08LogArgument = N3.frac (130645177558071259309573467140500154140481) (97709378136278240986551522360162025000000) := rfl
  have hInt23 : (97709378136278240986551522360162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97709378136278240986551522360162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (130645177558071259309573467140500154140481 : Int) * 97709378136278240986551522360162025000000 = (130645177558071259309573467140500154140481 : Int) * 97709378136278240986551522360162025000000 := rfl
  have hBridge26 : ((q11EdgeS000G021082P08U ^ 2) + (q11EdgeS000G021082Y ^ 2)) = q11EdgeS000G021082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G021082P08AtanArgument_exact : q11EdgeS000G021082P08U / q11EdgeS000G021082Y = q11EdgeS000G021082P08AtanArgument := by
  have hBridge1 : q11EdgeS000G021082P08U = N3.frac (361255992157554372191) (312584993459824045000) := rfl
  have hBridge2 : q11EdgeS000G021082Y = N3.frac (2360387157500000) (62516998691964809) := rfl
  have hInt3 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62516998691964809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11801935787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2360387157500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (361255992157554372191 : Int) * 62516998691964809 * (11801935787500000000 : Int) = (361255992157554372191 : Int) * 312584993459824045000 * (2360387157500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G021082P08U / q11EdgeS000G021082Y) = N3.frac (361255992157554372191) (11801935787500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G021082P08AtanArgument = N3.frac (361255992157554372191) (11801935787500000000) := rfl
  have hInt10 : (11801935787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (11801935787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (361255992157554372191 : Int) * 11801935787500000000 = (361255992157554372191 : Int) * 11801935787500000000 := rfl
  have hBridge13 : (q11EdgeS000G021082P08U / q11EdgeS000G021082Y) = q11EdgeS000G021082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G021082P08LogK : Int := 1
def q11EdgeS000G021082P08LogDown : Rat := ((735067066119 : Rat) / 1099511627776)
def q11EdgeS000G021082P08LogUp : Rat := ((91883383265 : Rat) / 137438953472)
def q11EdgeS000G021082P08LogY : Rat := ((-364444561657 : Rat) / 1834578693895)
theorem q11EdgeS000G021082P08LogK_exact : logRed q11EdgeS000G021082P08LogArgument = q11EdgeS000G021082P08LogK := by
  have hBridge1 : q11EdgeS000G021082P08LogArgument = N3.frac (130645177558071259309573467140500154140481) (97709378136278240986551522360162025000000) := rfl
  have hInt2 : (97709378136278240986551522360162025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (916858087991538608811411477677243257921 : Int) * 130645177558071259309573467140500154140481 + (-1225911882625464761994453910377268761358 : Int) * 97709378136278240986551522360162025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G021082P08LogArgument.num = (130645177558071259309573467140500154140481 : Int) ∧ q11EdgeS000G021082P08LogArgument.den = (97709378136278240986551522360162025000000 : Nat) := N3.canonical hInt2 (916858087991538608811411477677243257921) (-1225911882625464761994453910377268761358) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 130645177558071259309573467140500154140481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (130645177558071259309573467140500154140481 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 130645177558071259309573467140500154140481 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97709378136278240986551522360162025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97709378136278240986551522360162025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97709378136278240986551522360162025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (97709378136278240986551522360162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97709378136278240986551522360162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (130645177558071259309573467140500154140481 : Int) * 1 * (97709378136278240986551522360162025000000 : Int) = (130645177558071259309573467140500154140481 : Int) * 97709378136278240986551522360162025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS000G021082P08LogArgument / pow2z (0 : Int)) = N3.frac (130645177558071259309573467140500154140481) (97709378136278240986551522360162025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (97709378136278240986551522360162025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97709378136278240986551522360162024999999 rfl
  have hInt41 : (4 : Int) * 97709378136278240986551522360162025000000 < (130645177558071259309573467140500154140481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1098020129100813982514311980852362421442 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G021082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (136 : Int) - 136 = 0 := rfl
  have he : (Nat.log2 q11EdgeS000G021082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G021082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 130645177558071259309573467140500154140481 : Int) - (Nat.log2 97709378136278240986551522360162025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G021082P08LogArgument (0) he hBridge42
theorem q11EdgeS000G021082P08LogDown_exact : rdn (q11EdgeS000G021082P08LogArgument / pow2z q11EdgeS000G021082P08LogK) = q11EdgeS000G021082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G021082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G021082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G021082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P08LogArgument = N3.frac (130645177558071259309573467140500154140481) (97709378136278240986551522360162025000000) := rfl
  have hInt10 : (97709378136278240986551522360162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (195418756272556481973103044720324050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (130645177558071259309573467140500154140481 : Int) * 1 * (195418756272556481973103044720324050000000 : Int) = (130645177558071259309573467140500154140481 : Int) * 97709378136278240986551522360162025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082P08LogArgument / pow2z q11EdgeS000G021082P08LogK) = N3.frac (130645177558071259309573467140500154140481) (195418756272556481973103044720324050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (195418756272556481973103044720324050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (735067066119 : Int) * 195418756272556481973103044720324050000000 ≤ (130645177558071259309573467140500154140481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67453570786349402876720249323308535600256 rfl
  have hInt18 : (130645177558071259309573467140500154140481 : Int) * 1099511627776 < ((735067066119 : Int)+1) * 195418756272556481973103044720324050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127965185486207079096382795397015514399743 rfl
  have hBridge19 : (rdn (q11EdgeS000G021082P08LogArgument / pow2z q11EdgeS000G021082P08LogK)) = N3.frac (735067066119) 1099511627776 := root129_rdn_cert (735067066119 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G021082P08LogDown = N3.frac (735067066119) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (735067066119 : Int) * 1099511627776 = (735067066119 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G021082P08LogArgument / pow2z q11EdgeS000G021082P08LogK)) = q11EdgeS000G021082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G021082P08LogUp_exact : rup (q11EdgeS000G021082P08LogArgument / pow2z q11EdgeS000G021082P08LogK) = q11EdgeS000G021082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G021082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G021082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G021082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P08LogArgument = N3.frac (130645177558071259309573467140500154140481) (97709378136278240986551522360162025000000) := rfl
  have hInt10 : (97709378136278240986551522360162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (195418756272556481973103044720324050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (130645177558071259309573467140500154140481 : Int) * 1 * (195418756272556481973103044720324050000000 : Int) = (130645177558071259309573467140500154140481 : Int) * 97709378136278240986551522360162025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082P08LogArgument / pow2z q11EdgeS000G021082P08LogK) = N3.frac (130645177558071259309573467140500154140481) (195418756272556481973103044720324050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (195418756272556481973103044720324050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((735067066120 : Int)-1) * 195418756272556481973103044720324050000000 < (130645177558071259309573467140500154140481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67453570786349402876720249323308535600255 rfl
  have hInt18 : (130645177558071259309573467140500154140481 : Int) * 1099511627776 ≤ (735067066120 : Int) * 195418756272556481973103044720324050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 127965185486207079096382795397015514399744 rfl
  have hBridge19 : (rup (q11EdgeS000G021082P08LogArgument / pow2z q11EdgeS000G021082P08LogK)) = N3.frac (735067066120) 1099511627776 := root129_rup_cert (735067066120 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G021082P08LogUp = N3.frac (91883383265) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (735067066120 : Int) * 137438953472 = (91883383265 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G021082P08LogArgument / pow2z q11EdgeS000G021082P08LogK)) = q11EdgeS000G021082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G021082P08LogY_exact : logCoordinate q11EdgeS000G021082P08LogDown = q11EdgeS000G021082P08LogY := by
  have hBridge1 : q11EdgeS000G021082P08LogDown = N3.frac (735067066119) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((735067066119 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-364444561657 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G021082P08LogDown - (1 : Rat)) = N3.frac (-364444561657) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((735067066119 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1834578693895 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G021082P08LogDown + (1 : Rat)) = N3.frac (1834578693895) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1834578693895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1834578693895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-364444561657 : Int) * 1099511627776 * (1834578693895 : Int) = (-364444561657 : Int) * 1099511627776 * (1834578693895 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G021082P08LogDown - (1 : Rat)) / (q11EdgeS000G021082P08LogDown + (1 : Rat))) = N3.frac (-364444561657) (1834578693895) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G021082P08LogDown = ((q11EdgeS000G021082P08LogDown - (1 : Rat)) / (q11EdgeS000G021082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G021082P08LogDown = N3.frac (-364444561657) (1834578693895) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G021082P08LogY = N3.frac (-364444561657) (1834578693895) := rfl
  have hInt23 : (1834578693895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1834578693895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-364444561657 : Int) * 1834578693895 = (-364444561657 : Int) * 1834578693895 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G021082P08LogDown = q11EdgeS000G021082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G021082P08LogH0 : Rat := ((27575092952704675315057539672679196142481116096732236653509360948908726248228260659773761576680460531726043315159926681536692 : Rat) / 27208462678280466013785990004617803686349174571183151209279553565978759661169601078641753146216179063201118612022096318359375)
def q11EdgeS000G021082P08LogH1 : Rat := ((2760357778670541932892729880232947277132817930587294258817914324202387876156588704026645570925814133 : Rat) / 8084093226617934561505879110707564914748552712501097848060121488022558818431699272626381928337109375)
def q11EdgeS000G021082P08LogH2 : Rat := ((494354135613580951042141662318169391019355918086625478599269287161859173792 : Rat) / 2401920463842250133027487413788142430291442112332521264423255410227487859375)
def q11EdgeS000G021082P08LogH3 : Rat := ((105180393235337120870602686224298488139244941899533 : Rat) / 713651086510018477793468625285473005199634136689375)
def q11EdgeS000G021082P08LogH4 : Rat := ((3474349761065508280386556 : Rat) / 30291110856841356992439225)
def q11EdgeS000G021082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G021082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G021082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G021082P08LogP1 : Rat := ((132819838521362874585649 : Rat) / 3365678984093484110271025)
def q11EdgeS000G021082P08LogP2 : Rat := ((17641109504840909355179681605935167933436751201 : Rat) / 11327795023968547266562994052150365161898954550625)
def q11EdgeS000G021082P08LogP3 : Rat := ((2343089315770649358651721326382428154848784042046675906425611578114449 : Rat) / 38125721648289684651229958949018133814149874798928908959099292225833140625)
def q11EdgeS000G021082P08LogP4 : Rat := ((311208744561788274052032714155942455588511119946646432355780207017291079134939626677574942401 : Rat) / 128318940105046580341363160487421665313469090674620600762859071238453314578280940835339395687890625)
def q11EdgeS000G021082P08LogP5 : Rat := ((41334695199132785210815483848026725993249791449469209838070944980132760035128028526919042867965951782664907916203249 : Rat) / 431880359972705809742634761978060375973796421764811923956818310571091423193168271089551637241526651796843152571779306640625)
def q11EdgeS000G021082P08LogP6 : Rat := ((5490067541678569781330802526398899434730496786616505557897229273044082169552878588341226605399486439022905969852024572956659722994142573601 : Rat) / 1453570651202864708661066668654622208362223551567507238382235758632806430869735378430095474320571879807133542723035707577449618148482404551025390625)
theorem q11EdgeS000G021082P08LogH6_exact : hsum (q11EdgeS000G021082P08LogY ^ 2) 6 0 = q11EdgeS000G021082P08LogH6 := by
  have hBridge1 : q11EdgeS000G021082P08LogY = N3.frac (-364444561657) (1834578693895) := rfl
  have hInt2 : (1834578693895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834578693895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365678984093484110271025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364444561657 : Int) * (-364444561657 : Int) * (3365678984093484110271025 : Int) = (132819838521362874585649 : Int) * 1834578693895 * 1834578693895 := rfl
  have hBridge6 : (q11EdgeS000G021082P08LogY * q11EdgeS000G021082P08LogY) = N3.frac (132819838521362874585649) (3365678984093484110271025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P08LogY ^ 2) = (q11EdgeS000G021082P08LogY * q11EdgeS000G021082P08LogY) := pow_two q11EdgeS000G021082P08LogY
  have hBridge8 : (q11EdgeS000G021082P08LogY ^ 2) = N3.frac (132819838521362874585649) (3365678984093484110271025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G021082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G021082P08LogH5_exact : hsum (q11EdgeS000G021082P08LogY ^ 2) 5 1 = q11EdgeS000G021082P08LogH5 := by
  have hBridge1 : q11EdgeS000G021082P08LogY = N3.frac (-364444561657) (1834578693895) := rfl
  have hInt2 : (1834578693895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834578693895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365678984093484110271025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364444561657 : Int) * (-364444561657 : Int) * (3365678984093484110271025 : Int) = (132819838521362874585649 : Int) * 1834578693895 * 1834578693895 := rfl
  have hBridge6 : (q11EdgeS000G021082P08LogY * q11EdgeS000G021082P08LogY) = N3.frac (132819838521362874585649) (3365678984093484110271025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P08LogY ^ 2) = (q11EdgeS000G021082P08LogY * q11EdgeS000G021082P08LogY) := pow_two q11EdgeS000G021082P08LogY
  have hBridge8 : (q11EdgeS000G021082P08LogY ^ 2) = N3.frac (132819838521362874585649) (3365678984093484110271025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3365678984093484110271025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132819838521362874585649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3365678984093484110271025 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G021082P08LogY ^ 2) * q11EdgeS000G021082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G021082P08LogY ^ 2) * q11EdgeS000G021082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G021082P08LogY ^ 2) * q11EdgeS000G021082P08LogH6)) = q11EdgeS000G021082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082P08LogY ^ 2) 5 0 q11EdgeS000G021082P08LogH6 q11EdgeS000G021082P08LogH5 q11EdgeS000G021082P08LogH6_exact hBridge32
theorem q11EdgeS000G021082P08LogH4_exact : hsum (q11EdgeS000G021082P08LogY ^ 2) 4 2 = q11EdgeS000G021082P08LogH4 := by
  have hBridge1 : q11EdgeS000G021082P08LogY = N3.frac (-364444561657) (1834578693895) := rfl
  have hInt2 : (1834578693895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834578693895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365678984093484110271025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364444561657 : Int) * (-364444561657 : Int) * (3365678984093484110271025 : Int) = (132819838521362874585649 : Int) * 1834578693895 * 1834578693895 := rfl
  have hBridge6 : (q11EdgeS000G021082P08LogY * q11EdgeS000G021082P08LogY) = N3.frac (132819838521362874585649) (3365678984093484110271025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P08LogY ^ 2) = (q11EdgeS000G021082P08LogY * q11EdgeS000G021082P08LogY) := pow_two q11EdgeS000G021082P08LogY
  have hBridge8 : (q11EdgeS000G021082P08LogY ^ 2) = N3.frac (132819838521362874585649) (3365678984093484110271025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P08LogH4 = N3.frac (3474349761065508280386556) (30291110856841356992439225) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3365678984093484110271025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3365678984093484110271025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132819838521362874585649 : Int) * (1 : Int) * (3365678984093484110271025 : Int) = (12074530774669352235059 : Int) * 3365678984093484110271025 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G021082P08LogY ^ 2) * q11EdgeS000G021082P08LogH5) = N3.frac (12074530774669352235059) (3365678984093484110271025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3365678984093484110271025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (30291110856841356992439225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3365678984093484110271025 + (12074530774669352235059 : Int) * 9) * (30291110856841356992439225 : Int) = (3474349761065508280386556 : Int) * 9 * 3365678984093484110271025 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G021082P08LogY ^ 2) * q11EdgeS000G021082P08LogH5)) = N3.frac (3474349761065508280386556) (30291110856841356992439225) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (30291110856841356992439225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30291110856841356992439225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3474349761065508280386556 : Int) * 30291110856841356992439225 = (3474349761065508280386556 : Int) * 30291110856841356992439225 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G021082P08LogY ^ 2) * q11EdgeS000G021082P08LogH5)) = q11EdgeS000G021082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082P08LogY ^ 2) 4 1 q11EdgeS000G021082P08LogH5 q11EdgeS000G021082P08LogH4 q11EdgeS000G021082P08LogH5_exact hBridge32
theorem q11EdgeS000G021082P08LogH3_exact : hsum (q11EdgeS000G021082P08LogY ^ 2) 3 3 = q11EdgeS000G021082P08LogH3 := by
  have hBridge1 : q11EdgeS000G021082P08LogY = N3.frac (-364444561657) (1834578693895) := rfl
  have hInt2 : (1834578693895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834578693895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365678984093484110271025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364444561657 : Int) * (-364444561657 : Int) * (3365678984093484110271025 : Int) = (132819838521362874585649 : Int) * 1834578693895 * 1834578693895 := rfl
  have hBridge6 : (q11EdgeS000G021082P08LogY * q11EdgeS000G021082P08LogY) = N3.frac (132819838521362874585649) (3365678984093484110271025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P08LogY ^ 2) = (q11EdgeS000G021082P08LogY * q11EdgeS000G021082P08LogY) := pow_two q11EdgeS000G021082P08LogY
  have hBridge8 : (q11EdgeS000G021082P08LogY ^ 2) = N3.frac (132819838521362874585649) (3365678984093484110271025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P08LogH3 = N3.frac (105180393235337120870602686224298488139244941899533) (713651086510018477793468625285473005199634136689375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082P08LogH4 = N3.frac (3474349761065508280386556) (30291110856841356992439225) := rfl
  have hInt19 : (3365678984093484110271025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (30291110856841356992439225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (101950155215716925399066946469353286457090590955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132819838521362874585649 : Int) * (3474349761065508280386556 : Int) * (101950155215716925399066946469353286457090590955625 : Int) = (461462574231456495933677107849314526022050134844 : Int) * 3365678984093484110271025 * 30291110856841356992439225 := rfl
  have hBridge23 : ((q11EdgeS000G021082P08LogY ^ 2) * q11EdgeS000G021082P08LogH4) = N3.frac (461462574231456495933677107849314526022050134844) (101950155215716925399066946469353286457090590955625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (101950155215716925399066946469353286457090590955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (713651086510018477793468625285473005199634136689375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 101950155215716925399066946469353286457090590955625 + (461462574231456495933677107849314526022050134844 : Int) * 7) * (713651086510018477793468625285473005199634136689375 : Int) = (105180393235337120870602686224298488139244941899533 : Int) * 7 * 101950155215716925399066946469353286457090590955625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G021082P08LogY ^ 2) * q11EdgeS000G021082P08LogH4)) = N3.frac (105180393235337120870602686224298488139244941899533) (713651086510018477793468625285473005199634136689375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (713651086510018477793468625285473005199634136689375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (713651086510018477793468625285473005199634136689375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (105180393235337120870602686224298488139244941899533 : Int) * 713651086510018477793468625285473005199634136689375 = (105180393235337120870602686224298488139244941899533 : Int) * 713651086510018477793468625285473005199634136689375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G021082P08LogY ^ 2) * q11EdgeS000G021082P08LogH4)) = q11EdgeS000G021082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082P08LogY ^ 2) 3 2 q11EdgeS000G021082P08LogH4 q11EdgeS000G021082P08LogH3 q11EdgeS000G021082P08LogH4_exact hBridge32
theorem q11EdgeS000G021082P08LogH2_exact : hsum (q11EdgeS000G021082P08LogY ^ 2) 2 4 = q11EdgeS000G021082P08LogH2 := by
  have hBridge1 : q11EdgeS000G021082P08LogY = N3.frac (-364444561657) (1834578693895) := rfl
  have hInt2 : (1834578693895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834578693895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365678984093484110271025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364444561657 : Int) * (-364444561657 : Int) * (3365678984093484110271025 : Int) = (132819838521362874585649 : Int) * 1834578693895 * 1834578693895 := rfl
  have hBridge6 : (q11EdgeS000G021082P08LogY * q11EdgeS000G021082P08LogY) = N3.frac (132819838521362874585649) (3365678984093484110271025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P08LogY ^ 2) = (q11EdgeS000G021082P08LogY * q11EdgeS000G021082P08LogY) := pow_two q11EdgeS000G021082P08LogY
  have hBridge8 : (q11EdgeS000G021082P08LogY ^ 2) = N3.frac (132819838521362874585649) (3365678984093484110271025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P08LogH2 = N3.frac (494354135613580951042141662318169391019355918086625478599269287161859173792) (2401920463842250133027487413788142430291442112332521264423255410227487859375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082P08LogH3 = N3.frac (105180393235337120870602686224298488139244941899533) (713651086510018477793468625285473005199634136689375) := rfl
  have hInt19 : (3365678984093484110271025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (713651086510018477793468625285473005199634136689375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2401920463842250133027487413788142430291442112332521264423255410227487859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132819838521362874585649 : Int) * (105180393235337120870602686224298488139244941899533 : Int) * (2401920463842250133027487413788142430291442112332521264423255410227487859375 : Int) = (13970042845130924436644179560540904961067495620121225714618205116361601917 : Int) * 3365678984093484110271025 * 713651086510018477793468625285473005199634136689375 := rfl
  have hBridge23 : ((q11EdgeS000G021082P08LogY ^ 2) * q11EdgeS000G021082P08LogH3) = N3.frac (13970042845130924436644179560540904961067495620121225714618205116361601917) (2401920463842250133027487413788142430291442112332521264423255410227487859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2401920463842250133027487413788142430291442112332521264423255410227487859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2401920463842250133027487413788142430291442112332521264423255410227487859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2401920463842250133027487413788142430291442112332521264423255410227487859375 + (13970042845130924436644179560540904961067495620121225714618205116361601917 : Int) * 5) * (2401920463842250133027487413788142430291442112332521264423255410227487859375 : Int) = (494354135613580951042141662318169391019355918086625478599269287161859173792 : Int) * 5 * 2401920463842250133027487413788142430291442112332521264423255410227487859375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G021082P08LogY ^ 2) * q11EdgeS000G021082P08LogH3)) = N3.frac (494354135613580951042141662318169391019355918086625478599269287161859173792) (2401920463842250133027487413788142430291442112332521264423255410227487859375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2401920463842250133027487413788142430291442112332521264423255410227487859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2401920463842250133027487413788142430291442112332521264423255410227487859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (494354135613580951042141662318169391019355918086625478599269287161859173792 : Int) * 2401920463842250133027487413788142430291442112332521264423255410227487859375 = (494354135613580951042141662318169391019355918086625478599269287161859173792 : Int) * 2401920463842250133027487413788142430291442112332521264423255410227487859375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G021082P08LogY ^ 2) * q11EdgeS000G021082P08LogH3)) = q11EdgeS000G021082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082P08LogY ^ 2) 2 3 q11EdgeS000G021082P08LogH3 q11EdgeS000G021082P08LogH2 q11EdgeS000G021082P08LogH3_exact hBridge32
theorem q11EdgeS000G021082P08LogH1_exact : hsum (q11EdgeS000G021082P08LogY ^ 2) 1 5 = q11EdgeS000G021082P08LogH1 := by
  have hBridge1 : q11EdgeS000G021082P08LogY = N3.frac (-364444561657) (1834578693895) := rfl
  have hInt2 : (1834578693895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834578693895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365678984093484110271025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364444561657 : Int) * (-364444561657 : Int) * (3365678984093484110271025 : Int) = (132819838521362874585649 : Int) * 1834578693895 * 1834578693895 := rfl
  have hBridge6 : (q11EdgeS000G021082P08LogY * q11EdgeS000G021082P08LogY) = N3.frac (132819838521362874585649) (3365678984093484110271025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P08LogY ^ 2) = (q11EdgeS000G021082P08LogY * q11EdgeS000G021082P08LogY) := pow_two q11EdgeS000G021082P08LogY
  have hBridge8 : (q11EdgeS000G021082P08LogY ^ 2) = N3.frac (132819838521362874585649) (3365678984093484110271025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P08LogH1 = N3.frac (2760357778670541932892729880232947277132817930587294258817914324202387876156588704026645570925814133) (8084093226617934561505879110707564914748552712501097848060121488022558818431699272626381928337109375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082P08LogH2 = N3.frac (494354135613580951042141662318169391019355918086625478599269287161859173792) (2401920463842250133027487413788142430291442112332521264423255410227487859375) := rfl
  have hInt19 : (3365678984093484110271025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2401920463842250133027487413788142430291442112332521264423255410227487859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8084093226617934561505879110707564914748552712501097848060121488022558818431699272626381928337109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132819838521362874585649 : Int) * (494354135613580951042141662318169391019355918086625478599269287161859173792 : Int) * (8084093226617934561505879110707564914748552712501097848060121488022558818431699272626381928337109375 : Int) = (65660036464563745724103509997092305549967026420261642797873828194868270012688946484518261480111008 : Int) * 3365678984093484110271025 * 2401920463842250133027487413788142430291442112332521264423255410227487859375 := rfl
  have hBridge23 : ((q11EdgeS000G021082P08LogY ^ 2) * q11EdgeS000G021082P08LogH2) = N3.frac (65660036464563745724103509997092305549967026420261642797873828194868270012688946484518261480111008) (8084093226617934561505879110707564914748552712501097848060121488022558818431699272626381928337109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8084093226617934561505879110707564914748552712501097848060121488022558818431699272626381928337109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8084093226617934561505879110707564914748552712501097848060121488022558818431699272626381928337109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8084093226617934561505879110707564914748552712501097848060121488022558818431699272626381928337109375 + (65660036464563745724103509997092305549967026420261642797873828194868270012688946484518261480111008 : Int) * 3) * (8084093226617934561505879110707564914748552712501097848060121488022558818431699272626381928337109375 : Int) = (2760357778670541932892729880232947277132817930587294258817914324202387876156588704026645570925814133 : Int) * 3 * 8084093226617934561505879110707564914748552712501097848060121488022558818431699272626381928337109375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G021082P08LogY ^ 2) * q11EdgeS000G021082P08LogH2)) = N3.frac (2760357778670541932892729880232947277132817930587294258817914324202387876156588704026645570925814133) (8084093226617934561505879110707564914748552712501097848060121488022558818431699272626381928337109375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8084093226617934561505879110707564914748552712501097848060121488022558818431699272626381928337109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8084093226617934561505879110707564914748552712501097848060121488022558818431699272626381928337109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2760357778670541932892729880232947277132817930587294258817914324202387876156588704026645570925814133 : Int) * 8084093226617934561505879110707564914748552712501097848060121488022558818431699272626381928337109375 = (2760357778670541932892729880232947277132817930587294258817914324202387876156588704026645570925814133 : Int) * 8084093226617934561505879110707564914748552712501097848060121488022558818431699272626381928337109375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G021082P08LogY ^ 2) * q11EdgeS000G021082P08LogH2)) = q11EdgeS000G021082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082P08LogY ^ 2) 1 4 q11EdgeS000G021082P08LogH2 q11EdgeS000G021082P08LogH1 q11EdgeS000G021082P08LogH2_exact hBridge32
theorem q11EdgeS000G021082P08LogH0_exact : hsum (q11EdgeS000G021082P08LogY ^ 2) 0 6 = q11EdgeS000G021082P08LogH0 := by
  have hBridge1 : q11EdgeS000G021082P08LogY = N3.frac (-364444561657) (1834578693895) := rfl
  have hInt2 : (1834578693895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834578693895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365678984093484110271025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364444561657 : Int) * (-364444561657 : Int) * (3365678984093484110271025 : Int) = (132819838521362874585649 : Int) * 1834578693895 * 1834578693895 := rfl
  have hBridge6 : (q11EdgeS000G021082P08LogY * q11EdgeS000G021082P08LogY) = N3.frac (132819838521362874585649) (3365678984093484110271025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P08LogY ^ 2) = (q11EdgeS000G021082P08LogY * q11EdgeS000G021082P08LogY) := pow_two q11EdgeS000G021082P08LogY
  have hBridge8 : (q11EdgeS000G021082P08LogY ^ 2) = N3.frac (132819838521362874585649) (3365678984093484110271025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P08LogH0 = N3.frac (27575092952704675315057539672679196142481116096732236653509360948908726248228260659773761576680460531726043315159926681536692) (27208462678280466013785990004617803686349174571183151209279553565978759661169601078641753146216179063201118612022096318359375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082P08LogH1 = N3.frac (2760357778670541932892729880232947277132817930587294258817914324202387876156588704026645570925814133) (8084093226617934561505879110707564914748552712501097848060121488022558818431699272626381928337109375) := rfl
  have hInt19 : (3365678984093484110271025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8084093226617934561505879110707564914748552712501097848060121488022558818431699272626381928337109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27208462678280466013785990004617803686349174571183151209279553565978759661169601078641753146216179063201118612022096318359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132819838521362874585649 : Int) * (2760357778670541932892729880232947277132817930587294258817914324202387876156588704026645570925814133 : Int) * (27208462678280466013785990004617803686349174571183151209279553565978759661169601078641753146216179063201118612022096318359375 : Int) = (366630274424209301271549668061392456131941525549085444229807382929966587058659581132008430464281468524924703137830363177317 : Int) * 3365678984093484110271025 * 8084093226617934561505879110707564914748552712501097848060121488022558818431699272626381928337109375 := rfl
  have hBridge23 : ((q11EdgeS000G021082P08LogY ^ 2) * q11EdgeS000G021082P08LogH1) = N3.frac (366630274424209301271549668061392456131941525549085444229807382929966587058659581132008430464281468524924703137830363177317) (27208462678280466013785990004617803686349174571183151209279553565978759661169601078641753146216179063201118612022096318359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27208462678280466013785990004617803686349174571183151209279553565978759661169601078641753146216179063201118612022096318359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (27208462678280466013785990004617803686349174571183151209279553565978759661169601078641753146216179063201118612022096318359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 27208462678280466013785990004617803686349174571183151209279553565978759661169601078641753146216179063201118612022096318359375 + (366630274424209301271549668061392456131941525549085444229807382929966587058659581132008430464281468524924703137830363177317 : Int) * 1) * (27208462678280466013785990004617803686349174571183151209279553565978759661169601078641753146216179063201118612022096318359375 : Int) = (27575092952704675315057539672679196142481116096732236653509360948908726248228260659773761576680460531726043315159926681536692 : Int) * 1 * 27208462678280466013785990004617803686349174571183151209279553565978759661169601078641753146216179063201118612022096318359375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G021082P08LogY ^ 2) * q11EdgeS000G021082P08LogH1)) = N3.frac (27575092952704675315057539672679196142481116096732236653509360948908726248228260659773761576680460531726043315159926681536692) (27208462678280466013785990004617803686349174571183151209279553565978759661169601078641753146216179063201118612022096318359375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (27208462678280466013785990004617803686349174571183151209279553565978759661169601078641753146216179063201118612022096318359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (27208462678280466013785990004617803686349174571183151209279553565978759661169601078641753146216179063201118612022096318359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27575092952704675315057539672679196142481116096732236653509360948908726248228260659773761576680460531726043315159926681536692 : Int) * 27208462678280466013785990004617803686349174571183151209279553565978759661169601078641753146216179063201118612022096318359375 = (27575092952704675315057539672679196142481116096732236653509360948908726248228260659773761576680460531726043315159926681536692 : Int) * 27208462678280466013785990004617803686349174571183151209279553565978759661169601078641753146216179063201118612022096318359375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G021082P08LogY ^ 2) * q11EdgeS000G021082P08LogH1)) = q11EdgeS000G021082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082P08LogY ^ 2) 0 5 q11EdgeS000G021082P08LogH1 q11EdgeS000G021082P08LogH0 q11EdgeS000G021082P08LogH1_exact hBridge32
theorem q11EdgeS000G021082P08LogP0_exact : (q11EdgeS000G021082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G021082P08LogP0 := by
  have hBridge1 : q11EdgeS000G021082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G021082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G021082P08LogP1_exact : (q11EdgeS000G021082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G021082P08LogP1 := by
  have hBridge1 : q11EdgeS000G021082P08LogP1 = N3.frac (132819838521362874585649) (3365678984093484110271025) := rfl
  have hBridge2 : q11EdgeS000G021082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G021082P08LogY = N3.frac (-364444561657) (1834578693895) := rfl
  have hInt4 : (1834578693895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834578693895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365678984093484110271025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364444561657 : Int) * (-364444561657 : Int) * (3365678984093484110271025 : Int) = (132819838521362874585649 : Int) * 1834578693895 * 1834578693895 := rfl
  have hBridge8 : (q11EdgeS000G021082P08LogY * q11EdgeS000G021082P08LogY) = N3.frac (132819838521362874585649) (3365678984093484110271025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P08LogY ^ 2) = (q11EdgeS000G021082P08LogY * q11EdgeS000G021082P08LogY) := pow_two q11EdgeS000G021082P08LogY
  have hBridge10 : (q11EdgeS000G021082P08LogY ^ 2) = N3.frac (132819838521362874585649) (3365678984093484110271025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365678984093484110271025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3365678984093484110271025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (132819838521362874585649 : Int) * (3365678984093484110271025 : Int) = (132819838521362874585649 : Int) * 1 * 3365678984093484110271025 := rfl
  have hBridge15 : (q11EdgeS000G021082P08LogP0 * (q11EdgeS000G021082P08LogY ^ 2)) = N3.frac (132819838521362874585649) (3365678984093484110271025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3365678984093484110271025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3365678984093484110271025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (132819838521362874585649 : Int) * 3365678984093484110271025 = (132819838521362874585649 : Int) * 3365678984093484110271025 := rfl
  have hBridge19 : (q11EdgeS000G021082P08LogP0 * (q11EdgeS000G021082P08LogY ^ 2)) = q11EdgeS000G021082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P08LogY ^ 2) 0 q11EdgeS000G021082P08LogP0 q11EdgeS000G021082P08LogP1 q11EdgeS000G021082P08LogP0_exact hBridge19
theorem q11EdgeS000G021082P08LogP2_exact : (q11EdgeS000G021082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G021082P08LogP2 := by
  have hBridge1 : q11EdgeS000G021082P08LogP2 = N3.frac (17641109504840909355179681605935167933436751201) (11327795023968547266562994052150365161898954550625) := rfl
  have hBridge2 : q11EdgeS000G021082P08LogP1 = N3.frac (132819838521362874585649) (3365678984093484110271025) := rfl
  have hBridge3 : q11EdgeS000G021082P08LogY = N3.frac (-364444561657) (1834578693895) := rfl
  have hInt4 : (1834578693895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834578693895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365678984093484110271025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364444561657 : Int) * (-364444561657 : Int) * (3365678984093484110271025 : Int) = (132819838521362874585649 : Int) * 1834578693895 * 1834578693895 := rfl
  have hBridge8 : (q11EdgeS000G021082P08LogY * q11EdgeS000G021082P08LogY) = N3.frac (132819838521362874585649) (3365678984093484110271025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P08LogY ^ 2) = (q11EdgeS000G021082P08LogY * q11EdgeS000G021082P08LogY) := pow_two q11EdgeS000G021082P08LogY
  have hBridge10 : (q11EdgeS000G021082P08LogY ^ 2) = N3.frac (132819838521362874585649) (3365678984093484110271025) := hBridge9.trans hBridge8
  have hInt11 : (3365678984093484110271025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365678984093484110271025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11327795023968547266562994052150365161898954550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (132819838521362874585649 : Int) * (132819838521362874585649 : Int) * (11327795023968547266562994052150365161898954550625 : Int) = (17641109504840909355179681605935167933436751201 : Int) * 3365678984093484110271025 * 3365678984093484110271025 := rfl
  have hBridge15 : (q11EdgeS000G021082P08LogP1 * (q11EdgeS000G021082P08LogY ^ 2)) = N3.frac (17641109504840909355179681605935167933436751201) (11327795023968547266562994052150365161898954550625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11327795023968547266562994052150365161898954550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11327795023968547266562994052150365161898954550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17641109504840909355179681605935167933436751201 : Int) * 11327795023968547266562994052150365161898954550625 = (17641109504840909355179681605935167933436751201 : Int) * 11327795023968547266562994052150365161898954550625 := rfl
  have hBridge19 : (q11EdgeS000G021082P08LogP1 * (q11EdgeS000G021082P08LogY ^ 2)) = q11EdgeS000G021082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P08LogY ^ 2) 1 q11EdgeS000G021082P08LogP1 q11EdgeS000G021082P08LogP2 q11EdgeS000G021082P08LogP1_exact hBridge19
theorem q11EdgeS000G021082P08LogP3_exact : (q11EdgeS000G021082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G021082P08LogP3 := by
  have hBridge1 : q11EdgeS000G021082P08LogP3 = N3.frac (2343089315770649358651721326382428154848784042046675906425611578114449) (38125721648289684651229958949018133814149874798928908959099292225833140625) := rfl
  have hBridge2 : q11EdgeS000G021082P08LogP2 = N3.frac (17641109504840909355179681605935167933436751201) (11327795023968547266562994052150365161898954550625) := rfl
  have hBridge3 : q11EdgeS000G021082P08LogY = N3.frac (-364444561657) (1834578693895) := rfl
  have hInt4 : (1834578693895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834578693895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365678984093484110271025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364444561657 : Int) * (-364444561657 : Int) * (3365678984093484110271025 : Int) = (132819838521362874585649 : Int) * 1834578693895 * 1834578693895 := rfl
  have hBridge8 : (q11EdgeS000G021082P08LogY * q11EdgeS000G021082P08LogY) = N3.frac (132819838521362874585649) (3365678984093484110271025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P08LogY ^ 2) = (q11EdgeS000G021082P08LogY * q11EdgeS000G021082P08LogY) := pow_two q11EdgeS000G021082P08LogY
  have hBridge10 : (q11EdgeS000G021082P08LogY ^ 2) = N3.frac (132819838521362874585649) (3365678984093484110271025) := hBridge9.trans hBridge8
  have hInt11 : (11327795023968547266562994052150365161898954550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365678984093484110271025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38125721648289684651229958949018133814149874798928908959099292225833140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17641109504840909355179681605935167933436751201 : Int) * (132819838521362874585649 : Int) * (38125721648289684651229958949018133814149874798928908959099292225833140625 : Int) = (2343089315770649358651721326382428154848784042046675906425611578114449 : Int) * 11327795023968547266562994052150365161898954550625 * 3365678984093484110271025 := rfl
  have hBridge15 : (q11EdgeS000G021082P08LogP2 * (q11EdgeS000G021082P08LogY ^ 2)) = N3.frac (2343089315770649358651721326382428154848784042046675906425611578114449) (38125721648289684651229958949018133814149874798928908959099292225833140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38125721648289684651229958949018133814149874798928908959099292225833140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (38125721648289684651229958949018133814149874798928908959099292225833140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2343089315770649358651721326382428154848784042046675906425611578114449 : Int) * 38125721648289684651229958949018133814149874798928908959099292225833140625 = (2343089315770649358651721326382428154848784042046675906425611578114449 : Int) * 38125721648289684651229958949018133814149874798928908959099292225833140625 := rfl
  have hBridge19 : (q11EdgeS000G021082P08LogP2 * (q11EdgeS000G021082P08LogY ^ 2)) = q11EdgeS000G021082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P08LogY ^ 2) 2 q11EdgeS000G021082P08LogP2 q11EdgeS000G021082P08LogP3 q11EdgeS000G021082P08LogP2_exact hBridge19
theorem q11EdgeS000G021082P08LogP4_exact : (q11EdgeS000G021082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G021082P08LogP4 := by
  have hBridge1 : q11EdgeS000G021082P08LogP4 = N3.frac (311208744561788274052032714155942455588511119946646432355780207017291079134939626677574942401) (128318940105046580341363160487421665313469090674620600762859071238453314578280940835339395687890625) := rfl
  have hBridge2 : q11EdgeS000G021082P08LogP3 = N3.frac (2343089315770649358651721326382428154848784042046675906425611578114449) (38125721648289684651229958949018133814149874798928908959099292225833140625) := rfl
  have hBridge3 : q11EdgeS000G021082P08LogY = N3.frac (-364444561657) (1834578693895) := rfl
  have hInt4 : (1834578693895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834578693895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365678984093484110271025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364444561657 : Int) * (-364444561657 : Int) * (3365678984093484110271025 : Int) = (132819838521362874585649 : Int) * 1834578693895 * 1834578693895 := rfl
  have hBridge8 : (q11EdgeS000G021082P08LogY * q11EdgeS000G021082P08LogY) = N3.frac (132819838521362874585649) (3365678984093484110271025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P08LogY ^ 2) = (q11EdgeS000G021082P08LogY * q11EdgeS000G021082P08LogY) := pow_two q11EdgeS000G021082P08LogY
  have hBridge10 : (q11EdgeS000G021082P08LogY ^ 2) = N3.frac (132819838521362874585649) (3365678984093484110271025) := hBridge9.trans hBridge8
  have hInt11 : (38125721648289684651229958949018133814149874798928908959099292225833140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365678984093484110271025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (128318940105046580341363160487421665313469090674620600762859071238453314578280940835339395687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2343089315770649358651721326382428154848784042046675906425611578114449 : Int) * (132819838521362874585649 : Int) * (128318940105046580341363160487421665313469090674620600762859071238453314578280940835339395687890625 : Int) = (311208744561788274052032714155942455588511119946646432355780207017291079134939626677574942401 : Int) * 38125721648289684651229958949018133814149874798928908959099292225833140625 * 3365678984093484110271025 := rfl
  have hBridge15 : (q11EdgeS000G021082P08LogP3 * (q11EdgeS000G021082P08LogY ^ 2)) = N3.frac (311208744561788274052032714155942455588511119946646432355780207017291079134939626677574942401) (128318940105046580341363160487421665313469090674620600762859071238453314578280940835339395687890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (128318940105046580341363160487421665313469090674620600762859071238453314578280940835339395687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (128318940105046580341363160487421665313469090674620600762859071238453314578280940835339395687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (311208744561788274052032714155942455588511119946646432355780207017291079134939626677574942401 : Int) * 128318940105046580341363160487421665313469090674620600762859071238453314578280940835339395687890625 = (311208744561788274052032714155942455588511119946646432355780207017291079134939626677574942401 : Int) * 128318940105046580341363160487421665313469090674620600762859071238453314578280940835339395687890625 := rfl
  have hBridge19 : (q11EdgeS000G021082P08LogP3 * (q11EdgeS000G021082P08LogY ^ 2)) = q11EdgeS000G021082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P08LogY ^ 2) 3 q11EdgeS000G021082P08LogP3 q11EdgeS000G021082P08LogP4 q11EdgeS000G021082P08LogP3_exact hBridge19
theorem q11EdgeS000G021082P08LogP5_exact : (q11EdgeS000G021082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G021082P08LogP5 := by
  have hBridge1 : q11EdgeS000G021082P08LogP5 = N3.frac (41334695199132785210815483848026725993249791449469209838070944980132760035128028526919042867965951782664907916203249) (431880359972705809742634761978060375973796421764811923956818310571091423193168271089551637241526651796843152571779306640625) := rfl
  have hBridge2 : q11EdgeS000G021082P08LogP4 = N3.frac (311208744561788274052032714155942455588511119946646432355780207017291079134939626677574942401) (128318940105046580341363160487421665313469090674620600762859071238453314578280940835339395687890625) := rfl
  have hBridge3 : q11EdgeS000G021082P08LogY = N3.frac (-364444561657) (1834578693895) := rfl
  have hInt4 : (1834578693895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834578693895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365678984093484110271025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364444561657 : Int) * (-364444561657 : Int) * (3365678984093484110271025 : Int) = (132819838521362874585649 : Int) * 1834578693895 * 1834578693895 := rfl
  have hBridge8 : (q11EdgeS000G021082P08LogY * q11EdgeS000G021082P08LogY) = N3.frac (132819838521362874585649) (3365678984093484110271025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P08LogY ^ 2) = (q11EdgeS000G021082P08LogY * q11EdgeS000G021082P08LogY) := pow_two q11EdgeS000G021082P08LogY
  have hBridge10 : (q11EdgeS000G021082P08LogY ^ 2) = N3.frac (132819838521362874585649) (3365678984093484110271025) := hBridge9.trans hBridge8
  have hInt11 : (128318940105046580341363160487421665313469090674620600762859071238453314578280940835339395687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365678984093484110271025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (431880359972705809742634761978060375973796421764811923956818310571091423193168271089551637241526651796843152571779306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (311208744561788274052032714155942455588511119946646432355780207017291079134939626677574942401 : Int) * (132819838521362874585649 : Int) * (431880359972705809742634761978060375973796421764811923956818310571091423193168271089551637241526651796843152571779306640625 : Int) = (41334695199132785210815483848026725993249791449469209838070944980132760035128028526919042867965951782664907916203249 : Int) * 128318940105046580341363160487421665313469090674620600762859071238453314578280940835339395687890625 * 3365678984093484110271025 := rfl
  have hBridge15 : (q11EdgeS000G021082P08LogP4 * (q11EdgeS000G021082P08LogY ^ 2)) = N3.frac (41334695199132785210815483848026725993249791449469209838070944980132760035128028526919042867965951782664907916203249) (431880359972705809742634761978060375973796421764811923956818310571091423193168271089551637241526651796843152571779306640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (431880359972705809742634761978060375973796421764811923956818310571091423193168271089551637241526651796843152571779306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (431880359972705809742634761978060375973796421764811923956818310571091423193168271089551637241526651796843152571779306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41334695199132785210815483848026725993249791449469209838070944980132760035128028526919042867965951782664907916203249 : Int) * 431880359972705809742634761978060375973796421764811923956818310571091423193168271089551637241526651796843152571779306640625 = (41334695199132785210815483848026725993249791449469209838070944980132760035128028526919042867965951782664907916203249 : Int) * 431880359972705809742634761978060375973796421764811923956818310571091423193168271089551637241526651796843152571779306640625 := rfl
  have hBridge19 : (q11EdgeS000G021082P08LogP4 * (q11EdgeS000G021082P08LogY ^ 2)) = q11EdgeS000G021082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P08LogY ^ 2) 4 q11EdgeS000G021082P08LogP4 q11EdgeS000G021082P08LogP5 q11EdgeS000G021082P08LogP4_exact hBridge19
theorem q11EdgeS000G021082P08LogP6_exact : (q11EdgeS000G021082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G021082P08LogP6 := by
  have hBridge1 : q11EdgeS000G021082P08LogP6 = N3.frac (5490067541678569781330802526398899434730496786616505557897229273044082169552878588341226605399486439022905969852024572956659722994142573601) (1453570651202864708661066668654622208362223551567507238382235758632806430869735378430095474320571879807133542723035707577449618148482404551025390625) := rfl
  have hBridge2 : q11EdgeS000G021082P08LogP5 = N3.frac (41334695199132785210815483848026725993249791449469209838070944980132760035128028526919042867965951782664907916203249) (431880359972705809742634761978060375973796421764811923956818310571091423193168271089551637241526651796843152571779306640625) := rfl
  have hBridge3 : q11EdgeS000G021082P08LogY = N3.frac (-364444561657) (1834578693895) := rfl
  have hInt4 : (1834578693895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834578693895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365678984093484110271025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364444561657 : Int) * (-364444561657 : Int) * (3365678984093484110271025 : Int) = (132819838521362874585649 : Int) * 1834578693895 * 1834578693895 := rfl
  have hBridge8 : (q11EdgeS000G021082P08LogY * q11EdgeS000G021082P08LogY) = N3.frac (132819838521362874585649) (3365678984093484110271025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P08LogY ^ 2) = (q11EdgeS000G021082P08LogY * q11EdgeS000G021082P08LogY) := pow_two q11EdgeS000G021082P08LogY
  have hBridge10 : (q11EdgeS000G021082P08LogY ^ 2) = N3.frac (132819838521362874585649) (3365678984093484110271025) := hBridge9.trans hBridge8
  have hInt11 : (431880359972705809742634761978060375973796421764811923956818310571091423193168271089551637241526651796843152571779306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365678984093484110271025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1453570651202864708661066668654622208362223551567507238382235758632806430869735378430095474320571879807133542723035707577449618148482404551025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41334695199132785210815483848026725993249791449469209838070944980132760035128028526919042867965951782664907916203249 : Int) * (132819838521362874585649 : Int) * (1453570651202864708661066668654622208362223551567507238382235758632806430869735378430095474320571879807133542723035707577449618148482404551025390625 : Int) = (5490067541678569781330802526398899434730496786616505557897229273044082169552878588341226605399486439022905969852024572956659722994142573601 : Int) * 431880359972705809742634761978060375973796421764811923956818310571091423193168271089551637241526651796843152571779306640625 * 3365678984093484110271025 := rfl
  have hBridge15 : (q11EdgeS000G021082P08LogP5 * (q11EdgeS000G021082P08LogY ^ 2)) = N3.frac (5490067541678569781330802526398899434730496786616505557897229273044082169552878588341226605399486439022905969852024572956659722994142573601) (1453570651202864708661066668654622208362223551567507238382235758632806430869735378430095474320571879807133542723035707577449618148482404551025390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1453570651202864708661066668654622208362223551567507238382235758632806430869735378430095474320571879807133542723035707577449618148482404551025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1453570651202864708661066668654622208362223551567507238382235758632806430869735378430095474320571879807133542723035707577449618148482404551025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5490067541678569781330802526398899434730496786616505557897229273044082169552878588341226605399486439022905969852024572956659722994142573601 : Int) * 1453570651202864708661066668654622208362223551567507238382235758632806430869735378430095474320571879807133542723035707577449618148482404551025390625 = (5490067541678569781330802526398899434730496786616505557897229273044082169552878588341226605399486439022905969852024572956659722994142573601 : Int) * 1453570651202864708661066668654622208362223551567507238382235758632806430869735378430095474320571879807133542723035707577449618148482404551025390625 := rfl
  have hBridge19 : (q11EdgeS000G021082P08LogP5 * (q11EdgeS000G021082P08LogY ^ 2)) = q11EdgeS000G021082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P08LogY ^ 2) 5 q11EdgeS000G021082P08LogP5 q11EdgeS000G021082P08LogP6 q11EdgeS000G021082P08LogP5_exact hBridge19
def q11EdgeS000G021082P08LogPositive : QI := ⟨((159697211303 : Rat) / 549755813888), ((79848606511 : Rat) / 274877906944)⟩
theorem q11EdgeS000G021082P08LogPositive_exact : logPos q11EdgeS000G021082P08LogArgument q11EdgeS000G021082P08LogK = q11EdgeS000G021082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G021082P08LogArgument q11EdgeS000G021082P08LogK q11EdgeS000G021082P08LogDown q11EdgeS000G021082P08LogUp q11EdgeS000G021082P08LogY q11EdgeS000G021082P08LogH0 q11EdgeS000G021082P08LogP6 q11EdgeS000G021082P08LogPositive
    q11EdgeS000G021082P08LogDown_exact q11EdgeS000G021082P08LogUp_exact q11EdgeS000G021082P08LogY_exact q11EdgeS000G021082P08LogH0_exact q11EdgeS000G021082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082P08LogDown = N3.frac (735067066119) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G021082P08LogUp = N3.frac (91883383265) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G021082P08LogY = N3.frac (-364444561657) (1834578693895) := rfl
  have hBridge7 : q11EdgeS000G021082P08LogH0 = N3.frac (27575092952704675315057539672679196142481116096732236653509360948908726248228260659773761576680460531726043315159926681536692) (27208462678280466013785990004617803686349174571183151209279553565978759661169601078641753146216179063201118612022096318359375) := rfl
  have hBridge8 : q11EdgeS000G021082P08LogP6 = N3.frac (5490067541678569781330802526398899434730496786616505557897229273044082169552878588341226605399486439022905969852024572956659722994142573601) (1453570651202864708661066668654622208362223551567507238382235758632806430869735378430095474320571879807133542723035707577449618148482404551025390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (735067066119 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 735067066118 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G021082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1834578693895 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1834578693894 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-364444561657 : Int) * 1 < (0 : Int) * 1834578693895 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 364444561656 rfl
  have hBridge16 : q11EdgeS000G021082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G021082P08LogY) = N3.frac (364444561657) (1834578693895) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-364444561657) (1834578693895))
  have hInt18 : (1834578693895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (27208462678280466013785990004617803686349174571183151209279553565978759661169601078641753146216179063201118612022096318359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (49916065923210630924063438606721255305565984925712532250350373185002002606500639494932770667598284747084952840946472708615630296728515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-364444561657 : Int) * (27575092952704675315057539672679196142481116096732236653509360948908726248228260659773761576680460531726043315159926681536692 : Int) * (49916065923210630924063438606721255305565984925712532250350373185002002606500639494932770667598284747084952840946472708615630296728515625 : Int) = (-10049592663799485227770653417742456896929655672273706797289407641771234310037758629030786150603339631641786997604454582304898351101818644 : Int) * 1834578693895 * 27208462678280466013785990004617803686349174571183151209279553565978759661169601078641753146216179063201118612022096318359375 := rfl
  have hBridge22 : (q11EdgeS000G021082P08LogY * q11EdgeS000G021082P08LogH0) = N3.frac (-10049592663799485227770653417742456896929655672273706797289407641771234310037758629030786150603339631641786997604454582304898351101818644) (49916065923210630924063438606721255305565984925712532250350373185002002606500639494932770667598284747084952840946472708615630296728515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (49916065923210630924063438606721255305565984925712532250350373185002002606500639494932770667598284747084952840946472708615630296728515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49916065923210630924063438606721255305565984925712532250350373185002002606500639494932770667598284747084952840946472708615630296728515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-10049592663799485227770653417742456896929655672273706797289407641771234310037758629030786150603339631641786997604454582304898351101818644 : Int) * (49916065923210630924063438606721255305565984925712532250350373185002002606500639494932770667598284747084952840946472708615630296728515625 : Int) = (-20099185327598970455541306835484913793859311344547413594578815283542468620075517258061572301206679263283573995208909164609796702203637288 : Int) * 1 * 49916065923210630924063438606721255305565984925712532250350373185002002606500639494932770667598284747084952840946472708615630296728515625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G021082P08LogY * q11EdgeS000G021082P08LogH0)) = N3.frac (-20099185327598970455541306835484913793859311344547413594578815283542468620075517258061572301206679263283573995208909164609796702203637288) (49916065923210630924063438606721255305565984925712532250350373185002002606500639494932770667598284747084952840946472708615630296728515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1834578693895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1453570651202864708661066668654622208362223551567507238382235758632806430869735378430095474320571879807133542723035707577449618148482404551025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2666689746767856147897809383217915547871828630292725609312240490842538492843355739444558110839185271786035979312671030136884675018009337917609165015794677734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (364444561657 : Int) * (5490067541678569781330802526398899434730496786616505557897229273044082169552878588341226605399486439022905969852024572956659722994142573601 : Int) * (2666689746767856147897809383217915547871828630292725609312240490842538492843355739444558110839185271786035979312671030136884675018009337917609165015794677734375 : Int) = (2000825258694369941947790668845475075217580983328299432208959957069379292320588388810559280946521944642618825565049552645182469205507333814578305016857 : Int) * 1834578693895 * 1453570651202864708661066668654622208362223551567507238382235758632806430869735378430095474320571879807133542723035707577449618148482404551025390625 := rfl
  have hBridge32 : ((-q11EdgeS000G021082P08LogY) * q11EdgeS000G021082P08LogP6) = N3.frac (2000825258694369941947790668845475075217580983328299432208959957069379292320588388810559280946521944642618825565049552645182469205507333814578305016857) (2666689746767856147897809383217915547871828630292725609312240490842538492843355739444558110839185271786035979312671030136884675018009337917609165015794677734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1834578693895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1834578693895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3365678984093484110271025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-364444561657 : Int) * (-364444561657 : Int) * (3365678984093484110271025 : Int) = (132819838521362874585649 : Int) * 1834578693895 * 1834578693895 := rfl
  have hBridge37 : (q11EdgeS000G021082P08LogY * q11EdgeS000G021082P08LogY) = N3.frac (132819838521362874585649) (3365678984093484110271025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G021082P08LogY ^ 2) = (q11EdgeS000G021082P08LogY * q11EdgeS000G021082P08LogY) := pow_two q11EdgeS000G021082P08LogY
  have hBridge39 : (q11EdgeS000G021082P08LogY ^ 2) = N3.frac (132819838521362874585649) (3365678984093484110271025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3365678984093484110271025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3365678984093484110271025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3365678984093484110271025 - (132819838521362874585649 : Int) * 1) * (3365678984093484110271025 : Int) = (3232859145572121235685376 : Int) * 1 * 3365678984093484110271025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G021082P08LogY ^ 2)) = N3.frac (3232859145572121235685376) (3365678984093484110271025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2666689746767856147897809383217915547871828630292725609312240490842538492843355739444558110839185271786035979312671030136884675018009337917609165015794677734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3365678984093484110271025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2561454130648133289851083222023422917058947792900203274169051795171260923216980879687141051547564528916265867717575914724414474094941976910547963084800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3232859145572121235685376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2000825258694369941947790668845475075217580983328299432208959957069379292320588388810559280946521944642618825565049552645182469205507333814578305016857 : Int) * 3365678984093484110271025 * (2561454130648133289851083222023422917058947792900203274169051795171260923216980879687141051547564528916265867717575914724414474094941976910547963084800000000000 : Int) = (2000825258694369941947790668845475075217580983328299432208959957069379292320588388810559280946521944642618825565049552645182469205507333814578305016857 : Int) * 2666689746767856147897809383217915547871828630292725609312240490842538492843355739444558110839185271786035979312671030136884675018009337917609165015794677734375 * (3232859145572121235685376 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G021082P08LogY) * q11EdgeS000G021082P08LogP6) / ((1 : Rat) - (q11EdgeS000G021082P08LogY ^ 2))) = N3.frac (2000825258694369941947790668845475075217580983328299432208959957069379292320588388810559280946521944642618825565049552645182469205507333814578305016857) (2561454130648133289851083222023422917058947792900203274169051795171260923216980879687141051547564528916265867717575914724414474094941976910547963084800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2561454130648133289851083222023422917058947792900203274169051795171260923216980879687141051547564528916265867717575914724414474094941976910547963084800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1280727065324066644925541611011711458529473896450101637084525897585630461608490439843570525773782264458132933858787957362207237047470988455273981542400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2000825258694369941947790668845475075217580983328299432208959957069379292320588388810559280946521944642618825565049552645182469205507333814578305016857 : Int) * (1280727065324066644925541611011711458529473896450101637084525897585630461608490439843570525773782264458132933858787957362207237047470988455273981542400000000000 : Int) = (2000825258694369941947790668845475075217580983328299432208959957069379292320588388810559280946521944642618825565049552645182469205507333814578305016857 : Int) * 1 * 2561454130648133289851083222023422917058947792900203274169051795171260923216980879687141051547564528916265867717575914724414474094941976910547963084800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G021082P08LogY) * q11EdgeS000G021082P08LogP6) / ((1 : Rat) - (q11EdgeS000G021082P08LogY ^ 2)))) = N3.frac (2000825258694369941947790668845475075217580983328299432208959957069379292320588388810559280946521944642618825565049552645182469205507333814578305016857) (1280727065324066644925541611011711458529473896450101637084525897585630461608490439843570525773782264458132933858787957362207237047470988455273981542400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G021082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G021082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G021082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G021082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((91883383265 : Int) * 1099511627776 - (735067066119 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G021082P08LogUp - q11EdgeS000G021082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (735067066119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (735067066119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (735067066119 : Int) = (1 : Int) * 1099511627776 * (735067066119 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G021082P08LogUp - q11EdgeS000G021082P08LogDown) / q11EdgeS000G021082P08LogDown) = N3.frac (1) (735067066119) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (49916065923210630924063438606721255305565984925712532250350373185002002606500639494932770667598284747084952840946472708615630296728515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1280727065324066644925541611011711458529473896450101637084525897585630461608490439843570525773782264458132933858787957362207237047470988455273981542400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (5379053674361079908687274766249188125823790365090426875755008769859647938755659847342996208249885510724158322206909420921270395599378151512150722478080000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-20099185327598970455541306835484913793859311344547413594578815283542468620075517258061572301206679263283573995208909164609796702203637288 : Int) * 1280727065324066644925541611011711458529473896450101637084525897585630461608490439843570525773782264458132933858787957362207237047470988455273981542400000000000 - (2000825258694369941947790668845475075217580983328299432208959957069379292320588388810559280946521944642618825565049552645182469205507333814578305016857 : Int) * 49916065923210630924063438606721255305565984925712532250350373185002002606500639494932770667598284747084952840946472708615630296728515625) * (5379053674361079908687274766249188125823790365090426875755008769859647938755659847342996208249885510724158322206909420921270395599378151512150722478080000000000 : Int) = (-2165927845232710195705581473953710512590440947277539624125642334162058050322789993878778989235468505263976515051193257186146108780084602954499967730299907400809 : Int) * 49916065923210630924063438606721255305565984925712532250350373185002002606500639494932770667598284747084952840946472708615630296728515625 * 1280727065324066644925541611011711458529473896450101637084525897585630461608490439843570525773782264458132933858787957362207237047470988455273981542400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G021082P08LogY * q11EdgeS000G021082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G021082P08LogY) * q11EdgeS000G021082P08LogP6) / ((1 : Rat) - (q11EdgeS000G021082P08LogY ^ 2))))) = N3.frac (-2165927845232710195705581473953710512590440947277539624125642334162058050322789993878778989235468505263976515051193257186146108780084602954499967730299907400809) (5379053674361079908687274766249188125823790365090426875755008769859647938755659847342996208249885510724158322206909420921270395599378151512150722478080000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G021082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (5379053674361079908687274766249188125823790365090426875755008769859647938755659847342996208249885510724158322206909420921270395599378151512150722478080000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (262649105193412104916370838195761138956239763920430999792725037590803122009553703483544736730951440953328043076509249068421406035125886304304234496000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-2165927845232710195705581473953710512590440947277539624125642334162058050322789993878778989235468505263976515051193257186146108780084602954499967730299907400809 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 5379053674361079908687274766249188125823790365090426875755008769859647938755659847342996208249885510724158322206909420921270395599378151512150722478080000000000) * (262649105193412104916370838195761138956239763920430999792725037590803122009553703483544736730951440953328043076509249068421406035125886304304234496000000000000000000000 : Int) = (76296291173402662051583309639122636200766724357202384462912833870638521257085812845482106662310027781917651084830141011030710250984463739276163843340068317710918095707 : Int) * 5379053674361079908687274766249188125823790365090426875755008769859647938755659847342996208249885510724158322206909420921270395599378151512150722478080000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G021082P08LogY * q11EdgeS000G021082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G021082P08LogY) * q11EdgeS000G021082P08LogP6) / ((1 : Rat) - (q11EdgeS000G021082P08LogY ^ 2))))) + ((q11EdgeS000G021082P08LogK : Rat) * L2.lo)) = N3.frac (76296291173402662051583309639122636200766724357202384462912833870638521257085812845482106662310027781917651084830141011030710250984463739276163843340068317710918095707) (262649105193412104916370838195761138956239763920430999792725037590803122009553703483544736730951440953328043076509249068421406035125886304304234496000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (49916065923210630924063438606721255305565984925712532250350373185002002606500639494932770667598284747084952840946472708615630296728515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1280727065324066644925541611011711458529473896450101637084525897585630461608490439843570525773782264458132933858787957362207237047470988455273981542400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (26895268371805399543436373831245940629118951825452134378775043849298239693778299236714981041249427553620791611034547104606351977996890757560753612390400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-20099185327598970455541306835484913793859311344547413594578815283542468620075517258061572301206679263283573995208909164609796702203637288 : Int) * 1280727065324066644925541611011711458529473896450101637084525897585630461608490439843570525773782264458132933858787957362207237047470988455273981542400000000000 + (2000825258694369941947790668845475075217580983328299432208959957069379292320588388810559280946521944642618825565049552645182469205507333814578305016857 : Int) * 49916065923210630924063438606721255305565984925712532250350373185002002606500639494932770667598284747084952840946472708615630296728515625) * (26895268371805399543436373831245940629118951825452134378775043849298239693778299236714981041249427553620791611034547104606351977996890757560753612390400000000000 : Int) = (-10829639142128890113364369807961344471442251577249296820839635518033972054700019691929182616133852726565960900265975612198649332802759308141191818439210726296051 : Int) * 49916065923210630924063438606721255305565984925712532250350373185002002606500639494932770667598284747084952840946472708615630296728515625 * 1280727065324066644925541611011711458529473896450101637084525897585630461608490439843570525773782264458132933858787957362207237047470988455273981542400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G021082P08LogY * q11EdgeS000G021082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G021082P08LogY) * q11EdgeS000G021082P08LogP6) / ((1 : Rat) - (q11EdgeS000G021082P08LogY ^ 2))))) = N3.frac (-10829639142128890113364369807961344471442251577249296820839635518033972054700019691929182616133852726565960900265975612198649332802759308141191818439210726296051) (26895268371805399543436373831245940629118951825452134378775043849298239693778299236714981041249427553620791611034547104606351977996890757560753612390400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (26895268371805399543436373831245940629118951825452134378775043849298239693778299236714981041249427553620791611034547104606351977996890757560753612390400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (735067066119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (26895268371805399543436373831245940629118951825452134378775043849298239693778299236714981041249427553620791611034547104606351977996890757560753612390400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-10829639142128890113364369807961344471442251577249296820839635518033972054700019691929182616133852726565960900265975612198649332802759308141191818439210726296051 : Int) * 735067066119 + (1 : Int) * 26895268371805399543436373831245940629118951825452134378775043849298239693778299236714981041249427553620791611034547104606351977996890757560753612390400000000000) * (26895268371805399543436373831245940629118951825452134378775043849298239693778299236714981041249427553620791611034547104606351977996890757560753612390400000000000 : Int) = (-10829639142092301250100767511276394501821742291305749532600537608186488297922039282945387074180347069779016436077486992885912498247868953869810357037610726296051 : Int) * 26895268371805399543436373831245940629118951825452134378775043849298239693778299236714981041249427553620791611034547104606351977996890757560753612390400000000000 * 735067066119 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G021082P08LogY * q11EdgeS000G021082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G021082P08LogY) * q11EdgeS000G021082P08LogP6) / ((1 : Rat) - (q11EdgeS000G021082P08LogY ^ 2))))) + ((q11EdgeS000G021082P08LogUp - q11EdgeS000G021082P08LogDown) / q11EdgeS000G021082P08LogDown)) = N3.frac (-10829639142092301250100767511276394501821742291305749532600537608186488297922039282945387074180347069779016436077486992885912498247868953869810357037610726296051) (26895268371805399543436373831245940629118951825452134378775043849298239693778299236714981041249427553620791611034547104606351977996890757560753612390400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G021082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (26895268371805399543436373831245940629118951825452134378775043849298239693778299236714981041249427553620791611034547104606351977996890757560753612390400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (262649105193412104916370838195761138956239763920430999792725037590803122009553703483544736730951440953328043076509249068421406035125886304304234496000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-10829639142092301250100767511276394501821742291305749532600537608186488297922039282945387074180347069779016436077486992885912498247868953869810357037610726296051 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 26895268371805399543436373831245940629118951825452134378775043849298239693778299236714981041249427553620791611034547104606351977996890757560753612390400000000000) * (262649105193412104916370838195761138956239763920430999792725037590803122009553703483544736730951440953328043076509249068421406035125886304304234496000000000000000000000 : Int) = (76296291994410960181017246424903529371410267510651549781826828152369518210901103180421619471790240240683091711975929298124839521136696239347412218260827121085476236453 : Int) * 26895268371805399543436373831245940629118951825452134378775043849298239693778299236714981041249427553620791611034547104606351977996890757560753612390400000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G021082P08LogY * q11EdgeS000G021082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G021082P08LogY) * q11EdgeS000G021082P08LogP6) / ((1 : Rat) - (q11EdgeS000G021082P08LogY ^ 2))))) + ((q11EdgeS000G021082P08LogUp - q11EdgeS000G021082P08LogDown) / q11EdgeS000G021082P08LogDown)) + ((q11EdgeS000G021082P08LogK : Rat) * L2.hi)) = N3.frac (76296291994410960181017246424903529371410267510651549781826828152369518210901103180421619471790240240683091711975929298124839521136696239347412218260827121085476236453) (262649105193412104916370838195761138956239763920430999792725037590803122009553703483544736730951440953328043076509249068421406035125886304304234496000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (262649105193412104916370838195761138956239763920430999792725037590803122009553703483544736730951440953328043076509249068421406035125886304304234496000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (319394422606 : Int) * 262649105193412104916370838195761138956239763920430999792725037590803122009553703483544736730951440953328043076509249068421406035125886304304234496000000000000000000000 ≤ (76296291173402662051583309639122636200766724357202384462912833870638521257085812845482106662310027781917651084830141011030710250984463739276163843340068317710918095707 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 107206824252630676873781087972152538979290904825142410872618669804424315976419453405637542552146770538433115278892231105621021770728381976967356153377485618217727557632 rfl
  have hInt115 : (76296291173402662051583309639122636200766724357202384462912833870638521257085812845482106662310027781917651084830141011030710250984463739276163843340068317710918095707 : Int) * 1099511627776 < ((319394422606 : Int)+1) * 262649105193412104916370838195761138956239763920430999792725037590803122009553703483544736730951440953328043076509249068421406035125886304304234496000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 155442280940781428042589750223608599976948859095288588920106367786378806033134250077907194178804670414894927797617017962800384264397504327336878342622514381782272442367 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G021082P08LogY * q11EdgeS000G021082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G021082P08LogY) * q11EdgeS000G021082P08LogP6) / ((1 : Rat) - (q11EdgeS000G021082P08LogY ^ 2))))) + ((q11EdgeS000G021082P08LogK : Rat) * L2.lo))) = N3.frac (319394422606) 1099511627776 := root129_rdn_cert (319394422606 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (262649105193412104916370838195761138956239763920430999792725037590803122009553703483544736730951440953328043076509249068421406035125886304304234496000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((319394426044 : Int)-1) * 262649105193412104916370838195761138956239763920430999792725037590803122009553703483544736730951440953328043076509249068421406035125886304304234496000000000000000000000 < (76296291994410960181017246424903529371410267510651549781826828152369518210901103180421619471790240240683091711975929298124839521136696239347412218260827121085476236453 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90402568392629852097045470474561816496214218971448136528668869858841338947724556114368763271549117276897033722144069699696486516805490768831640312819828774604298518527 rfl
  have hInt119 : (76296291994410960181017246424903529371410267510651549781826828152369518210901103180421619471790240240683091711975929298124839521136696239347412218260827121085476236453 : Int) * 1099511627776 ≤ (319394426044 : Int) * 262649105193412104916370838195761138956239763920430999792725037590803122009553703483544736730951440953328043076509249068421406035125886304304234496000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 172246536800782252819325367721199322460025544948982863264056167731961783061829147369175973459402323676431009354365179368724919518320395535472594183180171225395701481472 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G021082P08LogY * q11EdgeS000G021082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G021082P08LogY) * q11EdgeS000G021082P08LogP6) / ((1 : Rat) - (q11EdgeS000G021082P08LogY ^ 2))))) + ((q11EdgeS000G021082P08LogUp - q11EdgeS000G021082P08LogDown) / q11EdgeS000G021082P08LogDown)) + ((q11EdgeS000G021082P08LogK : Rat) * L2.hi))) = N3.frac (319394426044) 1099511627776 := root129_rup_cert (319394426044 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G021082P08LogPositive.lo = N3.frac (159697211303) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G021082P08LogPositive.hi = N3.frac (79848606511) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (319394422606 : Int) * 549755813888 = (159697211303 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G021082P08LogY * q11EdgeS000G021082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G021082P08LogY) * q11EdgeS000G021082P08LogP6) / ((1 : Rat) - (q11EdgeS000G021082P08LogY ^ 2))))) + ((q11EdgeS000G021082P08LogK : Rat) * L2.lo))) = q11EdgeS000G021082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (319394426044 : Int) * 274877906944 = (79848606511 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G021082P08LogY * q11EdgeS000G021082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G021082P08LogY) * q11EdgeS000G021082P08LogP6) / ((1 : Rat) - (q11EdgeS000G021082P08LogY ^ 2))))) + ((q11EdgeS000G021082P08LogUp - q11EdgeS000G021082P08LogDown) / q11EdgeS000G021082P08LogDown)) + ((q11EdgeS000G021082P08LogK : Rat) * L2.hi))) = q11EdgeS000G021082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G021082P08LogValue : QI := ⟨((159697211303 : Rat) / 549755813888), ((79848606511 : Rat) / 274877906944)⟩
theorem q11EdgeS000G021082P08LogValue_exact : logI q11EdgeS000G021082P08LogArgument = q11EdgeS000G021082P08LogValue := by
  refine q11LogI082_exact q11EdgeS000G021082P08LogArgument q11EdgeS000G021082P08LogK q11EdgeS000G021082P08LogPositive q11EdgeS000G021082P08LogValue q11EdgeS000G021082P08LogK_exact q11EdgeS000G021082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082P08LogArgument = N3.frac (130645177558071259309573467140500154140481) (97709378136278240986551522360162025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97709378136278240986551522360162025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97709378136278240986551522360162024999999 rfl
  have hInt7 : (0 : Int) * 97709378136278240986551522360162025000000 < (130645177558071259309573467140500154140481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 130645177558071259309573467140500154140480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G021082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G021082P08LogPositive.lo = N3.frac (159697211303) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G021082P08LogPositive.hi = N3.frac (79848606511) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G021082P08LogValue.lo = N3.frac (159697211303) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G021082P08LogValue.hi = N3.frac (79848606511) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (159697211303 : Int) * 549755813888 = (159697211303 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G021082P08LogPositive.lo = q11EdgeS000G021082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (79848606511 : Int) * 274877906944 = (79848606511 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G021082P08LogPositive.hi = q11EdgeS000G021082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G021082P08AtanMagnitude : Rat := ((361255992157554372191 : Rat) / 11801935787500000000)
def q11EdgeS000G021082P08AtanReduced : Rat := ((11801935787500000000 : Rat) / 361255992157554372191)
def q11EdgeS000G021082P08AtanRatio : Rat := ((11801935787500000000 : Rat) / 361255992157554372191)
def q11EdgeS000G021082P08AtanDown : Rat := ((17960069743 : Rat) / 549755813888)
def q11EdgeS000G021082P08AtanUp : Rat := ((35920139487 : Rat) / 1099511627776)
def q11EdgeS000G021082P08AtanIndex : Nat := 0
theorem q11EdgeS000G021082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G021082P08AtanArgument = q11EdgeS000G021082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS000G021082P08AtanArgument = N3.frac (361255992157554372191) (11801935787500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11801935787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11801935787499999999 rfl
  have hInt5 : (0 : Int) * 11801935787500000000 ≤ (361255992157554372191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 361255992157554372191 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G021082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G021082P08AtanMagnitude = N3.frac (361255992157554372191) (11801935787500000000) := rfl
  have hInt8 : (11801935787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11801935787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (361255992157554372191 : Int) * 11801935787500000000 = (361255992157554372191 : Int) * 11801935787500000000 := rfl
  have hBridge11 : q11EdgeS000G021082P08AtanArgument = q11EdgeS000G021082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G021082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS000G021082P08AtanMagnitude = q11EdgeS000G021082P08AtanReduced := by
  have hBridge1 : q11EdgeS000G021082P08AtanMagnitude = N3.frac (361255992157554372191) (11801935787500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11801935787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11801935787499999999 rfl
  have hInt5 : (1 : Int) * 11801935787500000000 < (361255992157554372191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 349454056370054372190 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G021082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (11801935787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (361255992157554372191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (361255992157554372191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 11801935787500000000 * (361255992157554372191 : Int) = (11801935787500000000 : Int) * 1 * (361255992157554372191 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G021082P08AtanMagnitude) = N3.frac (11801935787500000000) (361255992157554372191) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G021082P08AtanReduced = N3.frac (11801935787500000000) (361255992157554372191) := rfl
  have hInt14 : (361255992157554372191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (361255992157554372191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11801935787500000000 : Int) * 361255992157554372191 = (11801935787500000000 : Int) * 361255992157554372191 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G021082P08AtanMagnitude) = q11EdgeS000G021082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G021082P08AtanIndex_exact : atIdx q11EdgeS000G021082P08AtanReduced = q11EdgeS000G021082P08AtanIndex := by
  have hBridge1 : q11EdgeS000G021082P08AtanReduced = N3.frac (11801935787500000000) (361255992157554372191) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (361255992157554372191 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 361255992157554372190 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (11801935787500000000 : Int) * 8 < (1 : Int) * 361255992157554372191 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 266840505857554372190 rfl
  have hBridge13 : q11EdgeS000G021082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G021082P08AtanIndex]
theorem q11EdgeS000G021082P08AtanRatio_exact : (q11EdgeS000G021082P08AtanReduced - (q11EdgeS000G021082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS000G021082P08AtanReduced * ((q11EdgeS000G021082P08AtanIndex : Rat) / 4)) = q11EdgeS000G021082P08AtanRatio := by
  have hBridge1 : q11EdgeS000G021082P08AtanReduced = N3.frac (11801935787500000000) (361255992157554372191) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G021082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G021082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G021082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G021082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (361255992157554372191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (361255992157554372191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((11801935787500000000 : Int) * 1 - (0 : Int) * 361255992157554372191) * (361255992157554372191 : Int) = (11801935787500000000 : Int) * 361255992157554372191 * 1 := rfl
  have hBridge16 : (q11EdgeS000G021082P08AtanReduced - ((q11EdgeS000G021082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (11801935787500000000) (361255992157554372191) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (361255992157554372191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11801935787500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 361255992157554372191 * 1 := rfl
  have hBridge22 : (q11EdgeS000G021082P08AtanReduced * ((q11EdgeS000G021082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G021082P08AtanReduced * ((q11EdgeS000G021082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (361255992157554372191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (361255992157554372191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (11801935787500000000 : Int) * 1 * (361255992157554372191 : Int) = (11801935787500000000 : Int) * 361255992157554372191 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G021082P08AtanReduced - ((q11EdgeS000G021082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G021082P08AtanReduced * ((q11EdgeS000G021082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (11801935787500000000) (361255992157554372191) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G021082P08AtanRatio = N3.frac (11801935787500000000) (361255992157554372191) := rfl
  have hInt35 : (361255992157554372191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (361255992157554372191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (11801935787500000000 : Int) * 361255992157554372191 = (11801935787500000000 : Int) * 361255992157554372191 := rfl
  have hBridge38 : ((q11EdgeS000G021082P08AtanReduced - ((q11EdgeS000G021082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G021082P08AtanReduced * ((q11EdgeS000G021082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G021082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G021082P08AtanDown_exact : rdn q11EdgeS000G021082P08AtanRatio = q11EdgeS000G021082P08AtanDown := by
  have hBridge1 : q11EdgeS000G021082P08AtanRatio = N3.frac (11801935787500000000) (361255992157554372191) := rfl
  have hInt2 : 0 < (361255992157554372191 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (35920139486 : Int) * 361255992157554372191 ≤ (11801935787500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 169278295870120566174 rfl
  have hInt4 : (11801935787500000000 : Int) * 1099511627776 < ((35920139486 : Int)+1) * 361255992157554372191 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 191977696287433806016 rfl
  have hBridge5 : (rdn q11EdgeS000G021082P08AtanRatio) = N3.frac (35920139486) 1099511627776 := root129_rdn_cert (35920139486 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G021082P08AtanDown = N3.frac (17960069743) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (35920139486 : Int) * 549755813888 = (17960069743 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G021082P08AtanRatio) = q11EdgeS000G021082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G021082P08AtanUp_exact : rup q11EdgeS000G021082P08AtanRatio = q11EdgeS000G021082P08AtanUp := by
  have hBridge1 : q11EdgeS000G021082P08AtanRatio = N3.frac (11801935787500000000) (361255992157554372191) := rfl
  have hInt2 : 0 < (361255992157554372191 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((35920139487 : Int)-1) * 361255992157554372191 < (11801935787500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 169278295870120566173 rfl
  have hInt4 : (11801935787500000000 : Int) * 1099511627776 ≤ (35920139487 : Int) * 361255992157554372191 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 191977696287433806017 rfl
  have hBridge5 : (rup q11EdgeS000G021082P08AtanRatio) = N3.frac (35920139487) 1099511627776 := root129_rup_cert (35920139487 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G021082P08AtanUp = N3.frac (35920139487) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (35920139487 : Int) * 1099511627776 = (35920139487 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G021082P08AtanRatio) = q11EdgeS000G021082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G021082P08AtanH0 : Rat := ((113437433009126214992189103476584457316688827977088803540399590945119867504206275539323653568870323871310520813226999801 : Rat) / (45 * 2 ^ 390))
def q11EdgeS000G021082P08AtanH1 : Rat := ((125075406230318315058123586459968088036674523528328154353415120935775478847862980610248856639271 : Rat) / (45 * 2 ^ 312))
def q11EdgeS000G021082P08AtanH2 : Rat := ((248273612556652755463896398370557859882945651458942196755408722979517881 : Rat) / (45 * 2 ^ 234))
def q11EdgeS000G021082P08AtanH3 : Rat := ((821412843775982034814376005959970373058519068765 : Rat) / (63 * 2 ^ 156))
def q11EdgeS000G021082P08AtanH4 : Rat := ((301967538817606310333413 : Rat) / (9 * 2 ^ 78))
def q11EdgeS000G021082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G021082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G021082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G021082P08AtanP1 : Rat := ((322564105173424086049 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G021082P08AtanP2 : Rat := ((104047601946331795233753255911930956430401 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G021082P08AtanP3 : Rat := ((33562021617259133835751629920591040505270925509837732903575649 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G021082P08AtanP4 : Rat := ((10825903470782307983734387677489268151542047515127026432946898706575926971957020801 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G021082P08AtanP5 : Rat := ((3492047865746761239682756056030326569348389026771486462959894955085201988191586874477562490322306905249 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G021082P08AtanP6 : Rat := ((1126409295037369405483451812020552342422062759928611554882619800093068851991936848422285931289641847668393969625089465771201 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G021082P08AtanH6_exact : hsum (-q11EdgeS000G021082P08AtanDown ^ 2) 6 0 = q11EdgeS000G021082P08AtanH6 := by
  have hBridge1 : q11EdgeS000G021082P08AtanDown = N3.frac (17960069743) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17960069743 : Int) * (17960069743 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (322564105173424086049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G021082P08AtanDown * q11EdgeS000G021082P08AtanDown) = N3.frac (322564105173424086049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P08AtanDown ^ 2) = (q11EdgeS000G021082P08AtanDown * q11EdgeS000G021082P08AtanDown) := pow_two q11EdgeS000G021082P08AtanDown
  have hBridge8 : (q11EdgeS000G021082P08AtanDown ^ 2) = N3.frac (322564105173424086049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082P08AtanDown ^ 2)) = N3.frac (-322564105173424086049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (322564105173424086049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G021082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G021082P08AtanH5_exact : hsum (-q11EdgeS000G021082P08AtanDown ^ 2) 5 1 = q11EdgeS000G021082P08AtanH5 := by
  have hBridge1 : q11EdgeS000G021082P08AtanDown = N3.frac (17960069743) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17960069743 : Int) * (17960069743 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (322564105173424086049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G021082P08AtanDown * q11EdgeS000G021082P08AtanDown) = N3.frac (322564105173424086049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P08AtanDown ^ 2) = (q11EdgeS000G021082P08AtanDown * q11EdgeS000G021082P08AtanDown) := pow_two q11EdgeS000G021082P08AtanDown
  have hBridge8 : (q11EdgeS000G021082P08AtanDown ^ 2) = N3.frac (322564105173424086049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082P08AtanDown ^ 2)) = N3.frac (-322564105173424086049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (322564105173424086049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-322564105173424086049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G021082P08AtanDown ^ 2)) * q11EdgeS000G021082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G021082P08AtanDown ^ 2)) * q11EdgeS000G021082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G021082P08AtanDown ^ 2)) * q11EdgeS000G021082P08AtanH6)) = q11EdgeS000G021082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082P08AtanDown ^ 2) 5 0 q11EdgeS000G021082P08AtanH6 q11EdgeS000G021082P08AtanH5 q11EdgeS000G021082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_14b739d07e12ba9a : q11EdgeS000G021082P08AtanH4 = N3.frac (301967538817606310333413) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G021082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P08AtanH4_exact : hsum (-q11EdgeS000G021082P08AtanDown ^ 2) 4 2 = q11EdgeS000G021082P08AtanH4 := by
  have hBridge1 : q11EdgeS000G021082P08AtanDown = N3.frac (17960069743) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17960069743 : Int) * (17960069743 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (322564105173424086049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G021082P08AtanDown * q11EdgeS000G021082P08AtanDown) = N3.frac (322564105173424086049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P08AtanDown ^ 2) = (q11EdgeS000G021082P08AtanDown * q11EdgeS000G021082P08AtanDown) := pow_two q11EdgeS000G021082P08AtanDown
  have hBridge8 : (q11EdgeS000G021082P08AtanDown ^ 2) = N3.frac (322564105173424086049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082P08AtanDown ^ 2)) = N3.frac (-322564105173424086049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (322564105173424086049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082P08AtanH4 = N3.frac (301967538817606310333413) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_14b739d07e12ba9a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-322564105173424086049 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-29324009561220371459 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G021082P08AtanDown ^ 2)) * q11EdgeS000G021082P08AtanH5) = N3.frac (-29324009561220371459) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-29324009561220371459 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (301967538817606310333413 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G021082P08AtanDown ^ 2)) * q11EdgeS000G021082P08AtanH5)) = N3.frac (301967538817606310333413) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (301967538817606310333413 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (301967538817606310333413 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G021082P08AtanDown ^ 2)) * q11EdgeS000G021082P08AtanH5)) = q11EdgeS000G021082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082P08AtanDown ^ 2) 4 1 q11EdgeS000G021082P08AtanH5 q11EdgeS000G021082P08AtanH4 q11EdgeS000G021082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5c82726bbd3458c2 : q11EdgeS000G021082P08AtanH3 = N3.frac (821412843775982034814376005959970373058519068765) (((63 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G021082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P08AtanH3_exact : hsum (-q11EdgeS000G021082P08AtanDown ^ 2) 3 3 = q11EdgeS000G021082P08AtanH3 := by
  have hBridge1 : q11EdgeS000G021082P08AtanDown = N3.frac (17960069743) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17960069743 : Int) * (17960069743 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (322564105173424086049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G021082P08AtanDown * q11EdgeS000G021082P08AtanDown) = N3.frac (322564105173424086049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P08AtanDown ^ 2) = (q11EdgeS000G021082P08AtanDown * q11EdgeS000G021082P08AtanDown) := pow_two q11EdgeS000G021082P08AtanDown
  have hBridge8 : (q11EdgeS000G021082P08AtanDown ^ 2) = N3.frac (322564105173424086049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082P08AtanDown ^ 2)) = N3.frac (-322564105173424086049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (322564105173424086049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082P08AtanH3 = N3.frac (821412843775982034814376005959970373058519068765) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5c82726bbd3458c2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082P08AtanH4 = N3.frac (301967538817606310333413) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_14b739d07e12ba9a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-322564105173424086049 : Int) * (301967538817606310333413 : Int) * (((9 * 2 ^ 156 : Nat) : Int) : Int) = (-97403888950122382170958920419832213991855237 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G021082P08AtanDown ^ 2)) * q11EdgeS000G021082P08AtanH4) = N3.frac (-97403888950122382170958920419832213991855237) (((9 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 156 : Nat) : Int) + (-97403888950122382170958920419832213991855237 : Int) * 7) * (((63 * 2 ^ 156 : Nat) : Int) : Int) = (821412843775982034814376005959970373058519068765 : Int) * 7 * ((9 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G021082P08AtanDown ^ 2)) * q11EdgeS000G021082P08AtanH4)) = N3.frac (821412843775982034814376005959970373058519068765) (((63 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (821412843775982034814376005959970373058519068765 : Int) * ((63 * 2 ^ 156 : Nat) : Int) = (821412843775982034814376005959970373058519068765 : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G021082P08AtanDown ^ 2)) * q11EdgeS000G021082P08AtanH4)) = q11EdgeS000G021082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082P08AtanDown ^ 2) 3 2 q11EdgeS000G021082P08AtanH4 q11EdgeS000G021082P08AtanH3 q11EdgeS000G021082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6259b94d699a9a30 : q11EdgeS000G021082P08AtanH2 = N3.frac (248273612556652755463896398370557859882945651458942196755408722979517881) (((45 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G021082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P08AtanH2_exact : hsum (-q11EdgeS000G021082P08AtanDown ^ 2) 2 4 = q11EdgeS000G021082P08AtanH2 := by
  have hBridge1 : q11EdgeS000G021082P08AtanDown = N3.frac (17960069743) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17960069743 : Int) * (17960069743 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (322564105173424086049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G021082P08AtanDown * q11EdgeS000G021082P08AtanDown) = N3.frac (322564105173424086049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P08AtanDown ^ 2) = (q11EdgeS000G021082P08AtanDown * q11EdgeS000G021082P08AtanDown) := pow_two q11EdgeS000G021082P08AtanDown
  have hBridge8 : (q11EdgeS000G021082P08AtanDown ^ 2) = N3.frac (322564105173424086049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082P08AtanDown ^ 2)) = N3.frac (-322564105173424086049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (322564105173424086049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082P08AtanH2 = N3.frac (248273612556652755463896398370557859882945651458942196755408722979517881) (((45 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6259b94d699a9a30
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082P08AtanH3 = N3.frac (821412843775982034814376005959970373058519068765) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5c82726bbd3458c2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((9 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-322564105173424086049 : Int) * (821412843775982034814376005959970373058519068765 : Int) * (((9 * 2 ^ 234 : Nat) : Int) : Int) = (-37851185561508176750962534283011281058854307838343846088429815451355 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G021082P08AtanDown ^ 2)) * q11EdgeS000G021082P08AtanH3) = N3.frac (-37851185561508176750962534283011281058854307838343846088429815451355) (((9 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((45 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 234 : Nat) : Int) + (-37851185561508176750962534283011281058854307838343846088429815451355 : Int) * 5) * (((45 * 2 ^ 234 : Nat) : Int) : Int) = (248273612556652755463896398370557859882945651458942196755408722979517881 : Int) * 5 * ((9 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G021082P08AtanDown ^ 2)) * q11EdgeS000G021082P08AtanH3)) = N3.frac (248273612556652755463896398370557859882945651458942196755408722979517881) (((45 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (248273612556652755463896398370557859882945651458942196755408722979517881 : Int) * ((45 * 2 ^ 234 : Nat) : Int) = (248273612556652755463896398370557859882945651458942196755408722979517881 : Int) * ((45 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G021082P08AtanDown ^ 2)) * q11EdgeS000G021082P08AtanH3)) = q11EdgeS000G021082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082P08AtanDown ^ 2) 2 3 q11EdgeS000G021082P08AtanH3 q11EdgeS000G021082P08AtanH2 q11EdgeS000G021082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cfe327f51d723f40 : q11EdgeS000G021082P08AtanH1 = N3.frac (125075406230318315058123586459968088036674523528328154353415120935775478847862980610248856639271) (((45 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G021082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P08AtanH1_exact : hsum (-q11EdgeS000G021082P08AtanDown ^ 2) 1 5 = q11EdgeS000G021082P08AtanH1 := by
  have hBridge1 : q11EdgeS000G021082P08AtanDown = N3.frac (17960069743) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17960069743 : Int) * (17960069743 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (322564105173424086049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G021082P08AtanDown * q11EdgeS000G021082P08AtanDown) = N3.frac (322564105173424086049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P08AtanDown ^ 2) = (q11EdgeS000G021082P08AtanDown * q11EdgeS000G021082P08AtanDown) := pow_two q11EdgeS000G021082P08AtanDown
  have hBridge8 : (q11EdgeS000G021082P08AtanDown ^ 2) = N3.frac (322564105173424086049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082P08AtanDown ^ 2)) = N3.frac (-322564105173424086049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (322564105173424086049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082P08AtanH1 = N3.frac (125075406230318315058123586459968088036674523528328154353415120935775478847862980610248856639271) (((45 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_cfe327f51d723f40
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082P08AtanH2 = N3.frac (248273612556652755463896398370557859882945651458942196755408722979517881) (((45 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6259b94d699a9a30
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((45 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt22 : (((45 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt23 : (-322564105173424086049 : Int) * (248273612556652755463896398370557859882945651458942196755408722979517881 : Int) * (((45 * 2 ^ 312 : Nat) : Int) : Int) = (-80084155672510082209716635904106178327694578506968885669348272557708209596426617659078142169 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((45 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G021082P08AtanDown ^ 2)) * q11EdgeS000G021082P08AtanH2) = N3.frac (-80084155672510082209716635904106178327694578506968885669348272557708209596426617659078142169) (((45 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((45 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt27 : (((45 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((45 * 2 ^ 312 : Nat) : Int) + (-80084155672510082209716635904106178327694578506968885669348272557708209596426617659078142169 : Int) * 3) * (((45 * 2 ^ 312 : Nat) : Int) : Int) = (125075406230318315058123586459968088036674523528328154353415120935775478847862980610248856639271 : Int) * 3 * ((45 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G021082P08AtanDown ^ 2)) * q11EdgeS000G021082P08AtanH2)) = N3.frac (125075406230318315058123586459968088036674523528328154353415120935775478847862980610248856639271) (((45 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (125075406230318315058123586459968088036674523528328154353415120935775478847862980610248856639271 : Int) * ((45 * 2 ^ 312 : Nat) : Int) = (125075406230318315058123586459968088036674523528328154353415120935775478847862980610248856639271 : Int) * ((45 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G021082P08AtanDown ^ 2)) * q11EdgeS000G021082P08AtanH2)) = q11EdgeS000G021082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082P08AtanDown ^ 2) 1 4 q11EdgeS000G021082P08AtanH2 q11EdgeS000G021082P08AtanH1 q11EdgeS000G021082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_158d483366a36b79 : q11EdgeS000G021082P08AtanH0 = N3.frac (113437433009126214992189103476584457316688827977088803540399590945119867504206275539323653568870323871310520813226999801) (((45 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G021082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P08AtanH0_exact : hsum (-q11EdgeS000G021082P08AtanDown ^ 2) 0 6 = q11EdgeS000G021082P08AtanH0 := by
  have hBridge1 : q11EdgeS000G021082P08AtanDown = N3.frac (17960069743) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17960069743 : Int) * (17960069743 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (322564105173424086049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G021082P08AtanDown * q11EdgeS000G021082P08AtanDown) = N3.frac (322564105173424086049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P08AtanDown ^ 2) = (q11EdgeS000G021082P08AtanDown * q11EdgeS000G021082P08AtanDown) := pow_two q11EdgeS000G021082P08AtanDown
  have hBridge8 : (q11EdgeS000G021082P08AtanDown ^ 2) = N3.frac (322564105173424086049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082P08AtanDown ^ 2)) = N3.frac (-322564105173424086049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (322564105173424086049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082P08AtanH0 = N3.frac (113437433009126214992189103476584457316688827977088803540399590945119867504206275539323653568870323871310520813226999801) (((45 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_158d483366a36b79
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082P08AtanH1 = N3.frac (125075406230318315058123586459968088036674523528328154353415120935775478847862980610248856639271) (((45 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_cfe327f51d723f40
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((45 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt22 : (((45 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt23 : (-322564105173424086049 : Int) * (125075406230318315058123586459968088036674523528328154353415120935775478847862980610248856639271 : Int) * (((45 * 2 ^ 390 : Nat) : Int) : Int) = (-40344836489885139174532011829150441940821121851682863291494059107811197705691021549433245198233174212567798856630279 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((45 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G021082P08AtanDown ^ 2)) * q11EdgeS000G021082P08AtanH1) = N3.frac (-40344836489885139174532011829150441940821121851682863291494059107811197705691021549433245198233174212567798856630279) (((45 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((45 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt27 : (((45 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((45 * 2 ^ 390 : Nat) : Int) + (-40344836489885139174532011829150441940821121851682863291494059107811197705691021549433245198233174212567798856630279 : Int) * 1) * (((45 * 2 ^ 390 : Nat) : Int) : Int) = (113437433009126214992189103476584457316688827977088803540399590945119867504206275539323653568870323871310520813226999801 : Int) * 1 * ((45 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G021082P08AtanDown ^ 2)) * q11EdgeS000G021082P08AtanH1)) = N3.frac (113437433009126214992189103476584457316688827977088803540399590945119867504206275539323653568870323871310520813226999801) (((45 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (113437433009126214992189103476584457316688827977088803540399590945119867504206275539323653568870323871310520813226999801 : Int) * ((45 * 2 ^ 390 : Nat) : Int) = (113437433009126214992189103476584457316688827977088803540399590945119867504206275539323653568870323871310520813226999801 : Int) * ((45 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G021082P08AtanDown ^ 2)) * q11EdgeS000G021082P08AtanH1)) = q11EdgeS000G021082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082P08AtanDown ^ 2) 0 5 q11EdgeS000G021082P08AtanH1 q11EdgeS000G021082P08AtanH0 q11EdgeS000G021082P08AtanH1_exact hBridge33
theorem q11EdgeS000G021082P08AtanP0_exact : (q11EdgeS000G021082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G021082P08AtanP0 := by
  have hBridge1 : q11EdgeS000G021082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G021082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d6085c99251bf83b : q11EdgeS000G021082P08AtanP1 = N3.frac (322564105173424086049) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G021082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P08AtanP1_exact : (q11EdgeS000G021082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G021082P08AtanP1 := by
  have hBridge1 : q11EdgeS000G021082P08AtanP1 = N3.frac (322564105173424086049) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d6085c99251bf83b
  have hBridge2 : q11EdgeS000G021082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G021082P08AtanDown = N3.frac (17960069743) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17960069743 : Int) * (17960069743 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (322564105173424086049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G021082P08AtanDown * q11EdgeS000G021082P08AtanDown) = N3.frac (322564105173424086049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P08AtanDown ^ 2) = (q11EdgeS000G021082P08AtanDown * q11EdgeS000G021082P08AtanDown) := pow_two q11EdgeS000G021082P08AtanDown
  have hBridge10 : (q11EdgeS000G021082P08AtanDown ^ 2) = N3.frac (322564105173424086049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (322564105173424086049 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (322564105173424086049 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082P08AtanP0 * (q11EdgeS000G021082P08AtanDown ^ 2)) = N3.frac (322564105173424086049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (322564105173424086049 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (322564105173424086049 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082P08AtanP0 * (q11EdgeS000G021082P08AtanDown ^ 2)) = q11EdgeS000G021082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P08AtanDown ^ 2) 0 q11EdgeS000G021082P08AtanP0 q11EdgeS000G021082P08AtanP1 q11EdgeS000G021082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_14c6eec0c7bc4739 : q11EdgeS000G021082P08AtanP2 = N3.frac (104047601946331795233753255911930956430401) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G021082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P08AtanP2_exact : (q11EdgeS000G021082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G021082P08AtanP2 := by
  have hBridge1 : q11EdgeS000G021082P08AtanP2 = N3.frac (104047601946331795233753255911930956430401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_14c6eec0c7bc4739
  have hBridge2 : q11EdgeS000G021082P08AtanP1 = N3.frac (322564105173424086049) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d6085c99251bf83b
  have hBridge3 : q11EdgeS000G021082P08AtanDown = N3.frac (17960069743) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17960069743 : Int) * (17960069743 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (322564105173424086049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G021082P08AtanDown * q11EdgeS000G021082P08AtanDown) = N3.frac (322564105173424086049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P08AtanDown ^ 2) = (q11EdgeS000G021082P08AtanDown * q11EdgeS000G021082P08AtanDown) := pow_two q11EdgeS000G021082P08AtanDown
  have hBridge10 : (q11EdgeS000G021082P08AtanDown ^ 2) = N3.frac (322564105173424086049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (322564105173424086049 : Int) * (322564105173424086049 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (104047601946331795233753255911930956430401 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082P08AtanP1 * (q11EdgeS000G021082P08AtanDown ^ 2)) = N3.frac (104047601946331795233753255911930956430401) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (104047601946331795233753255911930956430401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (104047601946331795233753255911930956430401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082P08AtanP1 * (q11EdgeS000G021082P08AtanDown ^ 2)) = q11EdgeS000G021082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P08AtanDown ^ 2) 1 q11EdgeS000G021082P08AtanP1 q11EdgeS000G021082P08AtanP2 q11EdgeS000G021082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_659e820dd20dd234 : q11EdgeS000G021082P08AtanP3 = N3.frac (33562021617259133835751629920591040505270925509837732903575649) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G021082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P08AtanP3_exact : (q11EdgeS000G021082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G021082P08AtanP3 := by
  have hBridge1 : q11EdgeS000G021082P08AtanP3 = N3.frac (33562021617259133835751629920591040505270925509837732903575649) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_659e820dd20dd234
  have hBridge2 : q11EdgeS000G021082P08AtanP2 = N3.frac (104047601946331795233753255911930956430401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_14c6eec0c7bc4739
  have hBridge3 : q11EdgeS000G021082P08AtanDown = N3.frac (17960069743) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17960069743 : Int) * (17960069743 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (322564105173424086049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G021082P08AtanDown * q11EdgeS000G021082P08AtanDown) = N3.frac (322564105173424086049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P08AtanDown ^ 2) = (q11EdgeS000G021082P08AtanDown * q11EdgeS000G021082P08AtanDown) := pow_two q11EdgeS000G021082P08AtanDown
  have hBridge10 : (q11EdgeS000G021082P08AtanDown ^ 2) = N3.frac (322564105173424086049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (104047601946331795233753255911930956430401 : Int) * (322564105173424086049 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (33562021617259133835751629920591040505270925509837732903575649 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082P08AtanP2 * (q11EdgeS000G021082P08AtanDown ^ 2)) = N3.frac (33562021617259133835751629920591040505270925509837732903575649) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33562021617259133835751629920591040505270925509837732903575649 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (33562021617259133835751629920591040505270925509837732903575649 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082P08AtanP2 * (q11EdgeS000G021082P08AtanDown ^ 2)) = q11EdgeS000G021082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P08AtanDown ^ 2) 2 q11EdgeS000G021082P08AtanP2 q11EdgeS000G021082P08AtanP3 q11EdgeS000G021082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b1f966d945a0cdc6 : q11EdgeS000G021082P08AtanP4 = N3.frac (10825903470782307983734387677489268151542047515127026432946898706575926971957020801) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G021082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P08AtanP4_exact : (q11EdgeS000G021082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G021082P08AtanP4 := by
  have hBridge1 : q11EdgeS000G021082P08AtanP4 = N3.frac (10825903470782307983734387677489268151542047515127026432946898706575926971957020801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b1f966d945a0cdc6
  have hBridge2 : q11EdgeS000G021082P08AtanP3 = N3.frac (33562021617259133835751629920591040505270925509837732903575649) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_659e820dd20dd234
  have hBridge3 : q11EdgeS000G021082P08AtanDown = N3.frac (17960069743) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17960069743 : Int) * (17960069743 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (322564105173424086049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G021082P08AtanDown * q11EdgeS000G021082P08AtanDown) = N3.frac (322564105173424086049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P08AtanDown ^ 2) = (q11EdgeS000G021082P08AtanDown * q11EdgeS000G021082P08AtanDown) := pow_two q11EdgeS000G021082P08AtanDown
  have hBridge10 : (q11EdgeS000G021082P08AtanDown ^ 2) = N3.frac (322564105173424086049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33562021617259133835751629920591040505270925509837732903575649 : Int) * (322564105173424086049 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (10825903470782307983734387677489268151542047515127026432946898706575926971957020801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082P08AtanP3 * (q11EdgeS000G021082P08AtanDown ^ 2)) = N3.frac (10825903470782307983734387677489268151542047515127026432946898706575926971957020801) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10825903470782307983734387677489268151542047515127026432946898706575926971957020801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (10825903470782307983734387677489268151542047515127026432946898706575926971957020801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082P08AtanP3 * (q11EdgeS000G021082P08AtanDown ^ 2)) = q11EdgeS000G021082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P08AtanDown ^ 2) 3 q11EdgeS000G021082P08AtanP3 q11EdgeS000G021082P08AtanP4 q11EdgeS000G021082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6d3b6d64f4f6f210 : q11EdgeS000G021082P08AtanP5 = N3.frac (3492047865746761239682756056030326569348389026771486462959894955085201988191586874477562490322306905249) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G021082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P08AtanP5_exact : (q11EdgeS000G021082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G021082P08AtanP5 := by
  have hBridge1 : q11EdgeS000G021082P08AtanP5 = N3.frac (3492047865746761239682756056030326569348389026771486462959894955085201988191586874477562490322306905249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6d3b6d64f4f6f210
  have hBridge2 : q11EdgeS000G021082P08AtanP4 = N3.frac (10825903470782307983734387677489268151542047515127026432946898706575926971957020801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b1f966d945a0cdc6
  have hBridge3 : q11EdgeS000G021082P08AtanDown = N3.frac (17960069743) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17960069743 : Int) * (17960069743 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (322564105173424086049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G021082P08AtanDown * q11EdgeS000G021082P08AtanDown) = N3.frac (322564105173424086049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P08AtanDown ^ 2) = (q11EdgeS000G021082P08AtanDown * q11EdgeS000G021082P08AtanDown) := pow_two q11EdgeS000G021082P08AtanDown
  have hBridge10 : (q11EdgeS000G021082P08AtanDown ^ 2) = N3.frac (322564105173424086049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10825903470782307983734387677489268151542047515127026432946898706575926971957020801 : Int) * (322564105173424086049 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (3492047865746761239682756056030326569348389026771486462959894955085201988191586874477562490322306905249 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082P08AtanP4 * (q11EdgeS000G021082P08AtanDown ^ 2)) = N3.frac (3492047865746761239682756056030326569348389026771486462959894955085201988191586874477562490322306905249) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3492047865746761239682756056030326569348389026771486462959894955085201988191586874477562490322306905249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (3492047865746761239682756056030326569348389026771486462959894955085201988191586874477562490322306905249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082P08AtanP4 * (q11EdgeS000G021082P08AtanDown ^ 2)) = q11EdgeS000G021082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P08AtanDown ^ 2) 4 q11EdgeS000G021082P08AtanP4 q11EdgeS000G021082P08AtanP5 q11EdgeS000G021082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_cd95c960215af58e : q11EdgeS000G021082P08AtanP6 = N3.frac (1126409295037369405483451812020552342422062759928611554882619800093068851991936848422285931289641847668393969625089465771201) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G021082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P08AtanP6_exact : (q11EdgeS000G021082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G021082P08AtanP6 := by
  have hBridge1 : q11EdgeS000G021082P08AtanP6 = N3.frac (1126409295037369405483451812020552342422062759928611554882619800093068851991936848422285931289641847668393969625089465771201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_cd95c960215af58e
  have hBridge2 : q11EdgeS000G021082P08AtanP5 = N3.frac (3492047865746761239682756056030326569348389026771486462959894955085201988191586874477562490322306905249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6d3b6d64f4f6f210
  have hBridge3 : q11EdgeS000G021082P08AtanDown = N3.frac (17960069743) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17960069743 : Int) * (17960069743 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (322564105173424086049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G021082P08AtanDown * q11EdgeS000G021082P08AtanDown) = N3.frac (322564105173424086049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P08AtanDown ^ 2) = (q11EdgeS000G021082P08AtanDown * q11EdgeS000G021082P08AtanDown) := pow_two q11EdgeS000G021082P08AtanDown
  have hBridge10 : (q11EdgeS000G021082P08AtanDown ^ 2) = N3.frac (322564105173424086049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3492047865746761239682756056030326569348389026771486462959894955085201988191586874477562490322306905249 : Int) * (322564105173424086049 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1126409295037369405483451812020552342422062759928611554882619800093068851991936848422285931289641847668393969625089465771201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082P08AtanP5 * (q11EdgeS000G021082P08AtanDown ^ 2)) = N3.frac (1126409295037369405483451812020552342422062759928611554882619800093068851991936848422285931289641847668393969625089465771201) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1126409295037369405483451812020552342422062759928611554882619800093068851991936848422285931289641847668393969625089465771201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1126409295037369405483451812020552342422062759928611554882619800093068851991936848422285931289641847668393969625089465771201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082P08AtanP5 * (q11EdgeS000G021082P08AtanDown ^ 2)) = q11EdgeS000G021082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P08AtanDown ^ 2) 5 q11EdgeS000G021082P08AtanP5 q11EdgeS000G021082P08AtanP6 q11EdgeS000G021082P08AtanP5_exact hBridge19
def q11EdgeS000G021082P08AtanSeries : QI := ⟨((8004743554825056885660520599690457846875477275584000114262206311880803140746561148226051341196209470730876651424027834098108348191782914247020067013196861 : Rat) / (585 * 2 ^ 507)), ((8004743555047984487815100314591482965256970862412909362199149213347971002288429410651774788435593796503326725427020271326349792915237586047822304339100611 : Rat) / (585 * 2 ^ 507))⟩
def q11EdgeS000G021082P08AtanShifted : QI := ⟨((8004743554825056885660520599690457846875477275584000114262206311880803140746561148226051341196209470730876651424027834098108348191782914247020067013196861 : Rat) / (585 * 2 ^ 507)), ((8004743555047984487815100314591482965256970862412909362199149213347971002288429410651774788435593796503326725427020271326349792915237586047822304339100611 : Rat) / (585 * 2 ^ 507))⟩
def q11EdgeS000G021082P08AtanPositive : QI := ⟨((7190999652488693946938362894292104606267975459266531801398890826909735590496362723491428165769283514536124434884646378542655960116196617026244946442273717473181364692873 : Rat) / (11157989501953125 * 2 ^ 507)), ((7190999652492945953533595612921890919029557486879621598810367986095253689684679308090749835168798561211248534550666027164511379642503020422596821331202764889089533499511 : Rat) / (11157989501953125 * 2 ^ 507))⟩
def q11EdgeS000G021082P08AtanValue : QI := ⟨((1691201457405 : Rat) / 1099511627776), ((1691201457407 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f3b56b9e5aa950ac : q11EdgeS000G021082P08AtanSeries.lo = N3.frac (8004743554825056885660520599690457846875477275584000114262206311880803140746561148226051341196209470730876651424027834098108348191782914247020067013196861) (((585 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G021082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_242f077dab7e75fc : q11EdgeS000G021082P08AtanSeries.hi = N3.frac (8004743555047984487815100314591482965256970862412909362199149213347971002288429410651774788435593796503326725427020271326349792915237586047822304339100611) (((585 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G021082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P08AtanSeries_exact : atser q11EdgeS000G021082P08AtanRatio = q11EdgeS000G021082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G021082P08AtanRatio q11EdgeS000G021082P08AtanDown q11EdgeS000G021082P08AtanUp q11EdgeS000G021082P08AtanH0 q11EdgeS000G021082P08AtanP6 q11EdgeS000G021082P08AtanSeries
    q11EdgeS000G021082P08AtanDown_exact q11EdgeS000G021082P08AtanUp_exact q11EdgeS000G021082P08AtanH0_exact q11EdgeS000G021082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082P08AtanDown = N3.frac (17960069743) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G021082P08AtanUp = N3.frac (35920139487) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G021082P08AtanH0 = N3.frac (113437433009126214992189103476584457316688827977088803540399590945119867504206275539323653568870323871310520813226999801) (((45 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_158d483366a36b79
  have hBridge7 : q11EdgeS000G021082P08AtanP6 = N3.frac (1126409295037369405483451812020552342422062759928611554882619800093068851991936848422285931289641847668393969625089465771201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_cd95c960215af58e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (17960069743 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17960069743 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G021082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((45 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt14 : (((45 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt15 : (17960069743 : Int) * (113437433009126214992189103476584457316688827977088803540399590945119867504206275539323653568870323871310520813226999801 : Int) * (((45 * 2 ^ 429 : Nat) : Int) : Int) = (2037344208310797176749328498684100620837537988297444517690001971463024105870464054544527757146481870451734710615209993316607121143 : Int) * 549755813888 * ((45 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G021082P08AtanDown * q11EdgeS000G021082P08AtanH0) = N3.frac (2037344208310797176749328498684100620837537988297444517690001971463024105870464054544527757146481870451734710615209993316607121143) (((45 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (17960069743 : Int) * (1126409295037369405483451812020552342422062759928611554882619800093068851991936848422285931289641847668393969625089465771201 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (20230389498034618313737241176268845819282264710240929226847523788224234472676130271315874841449673517615737631267230367865381240871343 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G021082P08AtanDown * q11EdgeS000G021082P08AtanP6) = N3.frac (20230389498034618313737241176268845819282264710240929226847523788224234472676130271315874841449673517615737631267230367865381240871343) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (20230389498034618313737241176268845819282264710240929226847523788224234472676130271315874841449673517615737631267230367865381240871343 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (20230389498034618313737241176268845819282264710240929226847523788224234472676130271315874841449673517615737631267230367865381240871343 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G021082P08AtanDown * q11EdgeS000G021082P08AtanP6) / (13 : Rat)) = N3.frac (20230389498034618313737241176268845819282264710240929226847523788224234472676130271315874841449673517615737631267230367865381240871343) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((45 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt32 : ((2037344208310797176749328498684100620837537988297444517690001971463024105870464054544527757146481870451734710615209993316607121143 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (20230389498034618313737241176268845819282264710240929226847523788224234472676130271315874841449673517615737631267230367865381240871343 : Int) * ((45 * 2 ^ 429 : Nat) : Int)) * (((585 * 2 ^ 507 : Nat) : Int) : Int) = (8004743554825056885660520599690457846875477275584000114262206311880803140746561148226051341196209470730876651424027834098108348191782914247020067013196861 : Int) * ((45 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G021082P08AtanDown * q11EdgeS000G021082P08AtanH0) - ((q11EdgeS000G021082P08AtanDown * q11EdgeS000G021082P08AtanP6) / (13 : Rat))) = N3.frac (8004743554825056885660520599690457846875477275584000114262206311880803140746561148226051341196209470730876651424027834098108348191782914247020067013196861) (((585 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((45 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt37 : ((2037344208310797176749328498684100620837537988297444517690001971463024105870464054544527757146481870451734710615209993316607121143 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (20230389498034618313737241176268845819282264710240929226847523788224234472676130271315874841449673517615737631267230367865381240871343 : Int) * ((45 * 2 ^ 429 : Nat) : Int)) * (((585 * 2 ^ 507 : Nat) : Int) : Int) = (8004743554825056887481255654513573495111828981448196237997610135802486771162838289166232443737061195149305387154498450683524735005833647354904378691617731 : Int) * ((45 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G021082P08AtanDown * q11EdgeS000G021082P08AtanH0) + ((q11EdgeS000G021082P08AtanDown * q11EdgeS000G021082P08AtanP6) / (13 : Rat))) = N3.frac (8004743554825056887481255654513573495111828981448196237997610135802486771162838289166232443737061195149305387154498450683524735005833647354904378691617731) (((585 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((35920139487 : Int) * 549755813888 - (17960069743 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G021082P08AtanUp - q11EdgeS000G021082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt47 : ((8004743554825056887481255654513573495111828981448196237997610135802486771162838289166232443737061195149305387154498450683524735005833647354904378691617731 : Int) * 1099511627776 + (1 : Int) * ((585 * 2 ^ 507 : Nat) : Int)) * (((585 * 2 ^ 507 : Nat) : Int) : Int) = (8004743555047984487815100314591482965256970862412909362199149213347971002288429410651774788435593796503326725427020271326349792915237586047822304339100611 : Int) * ((585 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G021082P08AtanDown * q11EdgeS000G021082P08AtanH0) + ((q11EdgeS000G021082P08AtanDown * q11EdgeS000G021082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G021082P08AtanUp - q11EdgeS000G021082P08AtanDown)) = N3.frac (8004743555047984487815100314591482965256970862412909362199149213347971002288429410651774788435593796503326725427020271326349792915237586047822304339100611) (((585 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G021082P08AtanSeries.lo = N3.frac (8004743554825056885660520599690457846875477275584000114262206311880803140746561148226051341196209470730876651424027834098108348191782914247020067013196861) (((585 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f3b56b9e5aa950ac
  have hBridge52 : q11EdgeS000G021082P08AtanSeries.hi = N3.frac (8004743555047984487815100314591482965256970862412909362199149213347971002288429410651774788435593796503326725427020271326349792915237586047822304339100611) (((585 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_242f077dab7e75fc
  have hInt53 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt54 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt55 : (8004743554825056885660520599690457846875477275584000114262206311880803140746561148226051341196209470730876651424027834098108348191782914247020067013196861 : Int) * ((585 * 2 ^ 507 : Nat) : Int) = (8004743554825056885660520599690457846875477275584000114262206311880803140746561148226051341196209470730876651424027834098108348191782914247020067013196861 : Int) * ((585 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G021082P08AtanDown * q11EdgeS000G021082P08AtanH0) - ((q11EdgeS000G021082P08AtanDown * q11EdgeS000G021082P08AtanP6) / (13 : Rat))) = q11EdgeS000G021082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt58 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt59 : (8004743555047984487815100314591482965256970862412909362199149213347971002288429410651774788435593796503326725427020271326349792915237586047822304339100611 : Int) * ((585 * 2 ^ 507 : Nat) : Int) = (8004743555047984487815100314591482965256970862412909362199149213347971002288429410651774788435593796503326725427020271326349792915237586047822304339100611 : Int) * ((585 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G021082P08AtanDown * q11EdgeS000G021082P08AtanH0) + ((q11EdgeS000G021082P08AtanDown * q11EdgeS000G021082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G021082P08AtanUp - q11EdgeS000G021082P08AtanDown)) = q11EdgeS000G021082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a12b74cc4386105e : q11EdgeS000G021082P08AtanShifted.lo = N3.frac (8004743554825056885660520599690457846875477275584000114262206311880803140746561148226051341196209470730876651424027834098108348191782914247020067013196861) (((585 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G021082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4c6a18103474695e : q11EdgeS000G021082P08AtanShifted.hi = N3.frac (8004743555047984487815100314591482965256970862412909362199149213347971002288429410651774788435593796503326725427020271326349792915237586047822304339100611) (((585 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G021082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P08AtanShifted_exact : atanS q11EdgeS000G021082P08AtanReduced = q11EdgeS000G021082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G021082P08AtanReduced q11EdgeS000G021082P08AtanRatio q11EdgeS000G021082P08AtanIndex q11EdgeS000G021082P08AtanSeries q11EdgeS000G021082P08AtanShifted
    q11EdgeS000G021082P08AtanIndex_exact q11EdgeS000G021082P08AtanRatio_exact q11EdgeS000G021082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082P08AtanSeries.lo = N3.frac (8004743554825056885660520599690457846875477275584000114262206311880803140746561148226051341196209470730876651424027834098108348191782914247020067013196861) (((585 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f3b56b9e5aa950ac
  have hBridge5 : q11EdgeS000G021082P08AtanSeries.hi = N3.frac (8004743555047984487815100314591482965256970862412909362199149213347971002288429410651774788435593796503326725427020271326349792915237586047822304339100611) (((585 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_242f077dab7e75fc
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt8 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt9 : ((0 : Int) * ((585 * 2 ^ 507 : Nat) : Int) + (8004743554825056885660520599690457846875477275584000114262206311880803140746561148226051341196209470730876651424027834098108348191782914247020067013196861 : Int) * 1) * (((585 * 2 ^ 507 : Nat) : Int) : Int) = (8004743554825056885660520599690457846875477275584000114262206311880803140746561148226051341196209470730876651424027834098108348191782914247020067013196861 : Int) * 1 * ((585 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G021082P08AtanSeries.lo) = N3.frac (8004743554825056885660520599690457846875477275584000114262206311880803140746561148226051341196209470730876651424027834098108348191782914247020067013196861) (((585 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt13 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt14 : ((0 : Int) * ((585 * 2 ^ 507 : Nat) : Int) + (8004743555047984487815100314591482965256970862412909362199149213347971002288429410651774788435593796503326725427020271326349792915237586047822304339100611 : Int) * 1) * (((585 * 2 ^ 507 : Nat) : Int) : Int) = (8004743555047984487815100314591482965256970862412909362199149213347971002288429410651774788435593796503326725427020271326349792915237586047822304339100611 : Int) * 1 * ((585 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G021082P08AtanSeries.hi) = N3.frac (8004743555047984487815100314591482965256970862412909362199149213347971002288429410651774788435593796503326725427020271326349792915237586047822304339100611) (((585 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G021082P08AtanShifted.lo = N3.frac (8004743554825056885660520599690457846875477275584000114262206311880803140746561148226051341196209470730876651424027834098108348191782914247020067013196861) (((585 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a12b74cc4386105e
  have hBridge17 : q11EdgeS000G021082P08AtanShifted.hi = N3.frac (8004743555047984487815100314591482965256970862412909362199149213347971002288429410651774788435593796503326725427020271326349792915237586047822304339100611) (((585 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4c6a18103474695e
  have hInt18 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt19 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt20 : (8004743554825056885660520599690457846875477275584000114262206311880803140746561148226051341196209470730876651424027834098108348191782914247020067013196861 : Int) * ((585 * 2 ^ 507 : Nat) : Int) = (8004743554825056885660520599690457846875477275584000114262206311880803140746561148226051341196209470730876651424027834098108348191782914247020067013196861 : Int) * ((585 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G021082P08AtanSeries.lo) = q11EdgeS000G021082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt23 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt24 : (8004743555047984487815100314591482965256970862412909362199149213347971002288429410651774788435593796503326725427020271326349792915237586047822304339100611 : Int) * ((585 * 2 ^ 507 : Nat) : Int) = (8004743555047984487815100314591482965256970862412909362199149213347971002288429410651774788435593796503326725427020271326349792915237586047822304339100611 : Int) * ((585 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G021082P08AtanSeries.hi) = q11EdgeS000G021082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G021082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_391c9775f77f2342 : q11EdgeS000G021082P08AtanPositive.lo = N3.frac (7190999652488693946938362894292104606267975459266531801398890826909735590496362723491428165769283514536124434884646378542655960116196617026244946442273717473181364692873) (((11157989501953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G021082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ac1eeeda7e9d6da3 : q11EdgeS000G021082P08AtanPositive.hi = N3.frac (7190999652492945953533595612921890919029557486879621598810367986095253689684679308090749835168798561211248534550666027164511379642503020422596821331202764889089533499511) (((11157989501953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G021082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P08AtanPositive_exact : atanP q11EdgeS000G021082P08AtanMagnitude = q11EdgeS000G021082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G021082P08AtanMagnitude q11EdgeS000G021082P08AtanReduced q11EdgeS000G021082P08AtanShifted q11EdgeS000G021082P08AtanPositive
    q11EdgeS000G021082P08AtanReduced_exact q11EdgeS000G021082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082P08AtanMagnitude = N3.frac (361255992157554372191) (11801935787500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11801935787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11801935787499999999 rfl
  have hInt7 : (1 : Int) * 11801935787500000000 < (361255992157554372191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 349454056370054372190 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G021082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G021082P08AtanShifted.lo = N3.frac (8004743554825056885660520599690457846875477275584000114262206311880803140746561148226051341196209470730876651424027834098108348191782914247020067013196861) (((585 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a12b74cc4386105e
  have hBridge24 : q11EdgeS000G021082P08AtanShifted.hi = N3.frac (8004743555047984487815100314591482965256970862412909362199149213347971002288429410651774788435593796503326725427020271326349792915237586047822304339100611) (((585 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4c6a18103474695e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt32 : (((11157989501953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt33 : ((157079632679489661923 : Int) * ((585 * 2 ^ 507 : Nat) : Int) - (8004743555047984487815100314591482965256970862412909362199149213347971002288429410651774788435593796503326725427020271326349792915237586047822304339100611 : Int) * 100000000000000000000) * (((11157989501953125 * 2 ^ 507 : Nat) : Int) : Int) = (7190999652488693946938362894292104606267975459266531801398890826909735590496362723491428165769283514536124434884646378542655960116196617026244946442273717473181364692873 : Int) * 100000000000000000000 * ((585 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G021082P08AtanShifted.hi) = N3.frac (7190999652488693946938362894292104606267975459266531801398890826909735590496362723491428165769283514536124434884646378542655960116196617026244946442273717473181364692873) (((11157989501953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt42 : (((11157989501953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt43 : ((314159265358979323847 : Int) * ((585 * 2 ^ 507 : Nat) : Int) - (8004743554825056885660520599690457846875477275584000114262206311880803140746561148226051341196209470730876651424027834098108348191782914247020067013196861 : Int) * 200000000000000000000) * (((11157989501953125 * 2 ^ 507 : Nat) : Int) : Int) = (7190999652492945953533595612921890919029557486879621598810367986095253689684679308090749835168798561211248534550666027164511379642503020422596821331202764889089533499511 : Int) * 200000000000000000000 * ((585 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G021082P08AtanShifted.lo) = N3.frac (7190999652492945953533595612921890919029557486879621598810367986095253689684679308090749835168798561211248534550666027164511379642503020422596821331202764889089533499511) (((11157989501953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G021082P08AtanPositive.lo = N3.frac (7190999652488693946938362894292104606267975459266531801398890826909735590496362723491428165769283514536124434884646378542655960116196617026244946442273717473181364692873) (((11157989501953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_391c9775f77f2342
  have hBridge46 : q11EdgeS000G021082P08AtanPositive.hi = N3.frac (7190999652492945953533595612921890919029557486879621598810367986095253689684679308090749835168798561211248534550666027164511379642503020422596821331202764889089533499511) (((11157989501953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ac1eeeda7e9d6da3
  have hInt47 : (((11157989501953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt48 : (((11157989501953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt49 : (7190999652488693946938362894292104606267975459266531801398890826909735590496362723491428165769283514536124434884646378542655960116196617026244946442273717473181364692873 : Int) * ((11157989501953125 * 2 ^ 507 : Nat) : Int) = (7190999652488693946938362894292104606267975459266531801398890826909735590496362723491428165769283514536124434884646378542655960116196617026244946442273717473181364692873 : Int) * ((11157989501953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G021082P08AtanShifted.hi) = q11EdgeS000G021082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((11157989501953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt52 : (((11157989501953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt53 : (7190999652492945953533595612921890919029557486879621598810367986095253689684679308090749835168798561211248534550666027164511379642503020422596821331202764889089533499511 : Int) * ((11157989501953125 * 2 ^ 507 : Nat) : Int) = (7190999652492945953533595612921890919029557486879621598810367986095253689684679308090749835168798561211248534550666027164511379642503020422596821331202764889089533499511 : Int) * ((11157989501953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G021082P08AtanShifted.lo) = q11EdgeS000G021082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G021082P08AtanValue_exact : atanI q11EdgeS000G021082P08AtanArgument = q11EdgeS000G021082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G021082P08AtanArgument q11EdgeS000G021082P08AtanMagnitude q11EdgeS000G021082P08AtanPositive q11EdgeS000G021082P08AtanValue
    q11EdgeS000G021082P08AtanMagnitude_exact q11EdgeS000G021082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082P08AtanArgument = N3.frac (361255992157554372191) (11801935787500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11801935787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11801935787499999999 rfl
  have hInt7 : (0 : Int) * 11801935787500000000 ≤ (361255992157554372191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 361255992157554372191 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G021082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G021082P08AtanPositive.lo = N3.frac (7190999652488693946938362894292104606267975459266531801398890826909735590496362723491428165769283514536124434884646378542655960116196617026244946442273717473181364692873) (((11157989501953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_391c9775f77f2342
  have hBridge10 : q11EdgeS000G021082P08AtanPositive.hi = N3.frac (7190999652492945953533595612921890919029557486879621598810367986095253689684679308090749835168798561211248534550666027164511379642503020422596821331202764889089533499511) (((11157989501953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ac1eeeda7e9d6da3
  have hInt11 : 0 < ((11157989501953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 11157989501953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt12 : (1691201457405 : Int) * ((11157989501953125 * 2 ^ 507 : Nat) : Int) ≤ (7190999652488693946938362894292104606267975459266531801398890826909735590496362723491428165769283514536124434884646378542655960116196617026244946442273717473181364692873 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 37403431633656367475232878395522682338203301575142247541287494102914776709007779463910034330671086208730445900409301735468437038508220003466685352375918729886536040448 rfl
  have hInt13 : (7190999652488693946938362894292104606267975459266531801398890826909735590496362723491428165769283514536124434884646378542655960116196617026244946442273717473181364692873 : Int) * 1099511627776 < ((1691201457405 : Int)+1) * ((11157989501953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4637727197319573598241847132942723177150897276879918547985385968632041939347473213228260385617214489800226366147009256712754451338793916071233482225224081270113463959551 rfl
  have hBridge14 : (rdn q11EdgeS000G021082P08AtanPositive.lo) = N3.frac (1691201457405) 1099511627776 := root129_rdn_cert (1691201457405 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((11157989501953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 11157989501953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt16 : ((1691201457407 : Int)-1) * ((11157989501953125 * 2 ^ 507 : Nat) : Int) < (7190999652492945953533595612921890919029557486879621598810367986095253689684679308090749835168798561211248534550666027164511379642503020422596821331202764889089533499511 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 37403495519040423928301930589373800664045799871404012727889635823350354669508253662257049153100980791495444868798155983773999916150943124642643409053080651821310017535 rfl
  have hInt17 : (7190999652492945953533595612921890919029557486879621598810367986095253689684679308090749835168798561211248534550666027164511379642503020422596821331202764889089533499511 : Int) * 1099511627776 ≤ (1691201457407 : Int) * ((11157989501953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4637727133434189541788778080748872058825054778583656782798783826911606361386972739029913370794784595217461367178620402464448888461151192950057524168546919348178689982464 rfl
  have hBridge18 : (rup q11EdgeS000G021082P08AtanPositive.hi) = N3.frac (1691201457407) 1099511627776 := root129_rup_cert (1691201457407 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G021082P08AtanValue.lo = N3.frac (1691201457405) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G021082P08AtanValue.hi = N3.frac (1691201457407) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1691201457405 : Int) * 1099511627776 = (1691201457405 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G021082P08AtanPositive.lo) = q11EdgeS000G021082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1691201457407 : Int) * 1099511627776 = (1691201457407 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G021082P08AtanPositive.hi) = q11EdgeS000G021082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G021082P08 : EV := ⟨⟨((-1022295200183 : Rat) / 1099511627776), ((-1022295198195 : Rat) / 1099511627776)⟩, ⟨((159697211303 : Rat) / 1099511627776), ((79848606511 : Rat) / 549755813888)⟩, ⟨((1691201457405 : Rat) / 1099511627776), ((1691201457407 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G021082P08AtU_exact : edge q11EdgeS000G021082P08U q11EdgeS000G021082Y = q11EdgeS000G021082P08 := by
  refine q11Edge082_exact q11EdgeS000G021082P08U q11EdgeS000G021082Y q11EdgeS000G021082P08LogArgument q11EdgeS000G021082P08AtanArgument q11EdgeS000G021082P08LogValue q11EdgeS000G021082P08AtanValue q11EdgeS000G021082P08
    q11EdgeS000G021082P08LogArgument_exact q11EdgeS000G021082P08AtanArgument_exact q11EdgeS000G021082P08LogValue_exact q11EdgeS000G021082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082P08U = N3.frac (361255992157554372191) (312584993459824045000) := rfl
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
  have hInt18 : (0 : Int) * 312584993459824045000 ≤ (361255992157554372191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 361255992157554372191 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G021082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62516998691964809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62516998691964808 rfl
  have hInt22 : (0 : Int) * 62516998691964809 ≤ (2360387157500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2360387157500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G021082P08LogValue.lo = N3.frac (159697211303) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G021082P08LogValue.hi = N3.frac (79848606511) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (159697211303 : Int) * (1099511627776 : Int) = (159697211303 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P08LogValue.lo) = N3.frac (159697211303) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (79848606511 : Int) * (549755813888 : Int) = (79848606511 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P08LogValue.hi) = N3.frac (79848606511) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G021082P08AtanValue.lo = N3.frac (1691201457405) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G021082P08AtanValue.hi = N3.frac (1691201457407) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((159697211303 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-939814416473 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P08LogValue.lo) - (1 : Rat)) = N3.frac (-939814416473) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (343690834977361449776494673920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (361255992157554372191 : Int) * (-939814416473 : Int) * (343690834977361449776494673920000 : Int) = (-339513589466926626579454523502343 : Int) * 312584993459824045000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G021082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P08LogValue.lo) - (1 : Rat))) = N3.frac (-339513589466926626579454523502343) (343690834977361449776494673920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62516998691964809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2148067718608509061103091712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2360387157500000 : Int) * (1691201457405 : Int) * (2148067718608509061103091712 : Int) = (124746568775126414883984375 : Int) * 62516998691964809 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G021082Y * q11EdgeS000G021082P08AtanValue.lo) = N3.frac (124746568775126414883984375) (2148067718608509061103091712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (343690834977361449776494673920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2148067718608509061103091712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (343690834977361449776494673920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-339513589466926626579454523502343 : Int) * 2148067718608509061103091712 + (124746568775126414883984375 : Int) * 343690834977361449776494673920000) * (343690834977361449776494673920000 : Int) = (-319554138462906400198017023502343 : Int) * 343690834977361449776494673920000 * 2148067718608509061103091712 := rfl
  have hBridge57 : ((q11EdgeS000G021082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082P08AtanValue.lo)) = N3.frac (-319554138462906400198017023502343) (343690834977361449776494673920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((79848606511 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-469907207377 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P08LogValue.hi) - (1 : Rat)) = N3.frac (-469907207377) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (171845417488680724888247336960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (361255992157554372191 : Int) * (-469907207377 : Int) * (171845417488680724888247336960000 : Int) = (-169756794422963788030309278853007 : Int) * 312584993459824045000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G021082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P08LogValue.hi) - (1 : Rat))) = N3.frac (-169756794422963788030309278853007) (171845417488680724888247336960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62516998691964809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2148067718608509061103091712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2360387157500000 : Int) * (1691201457407 : Int) * (2148067718608509061103091712 : Int) = (124746568775273939081328125 : Int) * 62516998691964809 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G021082Y * q11EdgeS000G021082P08AtanValue.hi) = N3.frac (124746568775273939081328125) (2148067718608509061103091712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (171845417488680724888247336960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2148067718608509061103091712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (171845417488680724888247336960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-169756794422963788030309278853007 : Int) * 2148067718608509061103091712 + (124746568775273939081328125 : Int) * 171845417488680724888247336960000) * (171845417488680724888247336960000 : Int) = (-159777068920941872903803028853007 : Int) * 171845417488680724888247336960000 * 2148067718608509061103091712 := rfl
  have hBridge77 : ((q11EdgeS000G021082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082P08AtanValue.hi)) = N3.frac (-159777068920941872903803028853007) (171845417488680724888247336960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (343690834977361449776494673920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-1022295200183 : Int) * 343690834977361449776494673920000 ≤ (-319554138462906400198017023502343 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 336634894758537044660108847480832 rfl
  have hInt80 : (-319554138462906400198017023502343 : Int) * 1099511627776 < ((-1022295200183 : Int)+1) * 343690834977361449776494673920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7055940218824405116385826439167 rfl
  have hBridge81 : (rdn ((q11EdgeS000G021082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082P08AtanValue.lo))) = N3.frac (-1022295200183) 1099511627776 := root129_rdn_cert (-1022295200183 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (171845417488680724888247336960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-1022295198195 : Int)-1) * 171845417488680724888247336960000 < (-159777068920941872903803028853007 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122287704657185173543575321837567 rfl
  have hInt84 : (-159777068920941872903803028853007 : Int) * 1099511627776 ≤ (-1022295198195 : Int) * 171845417488680724888247336960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49557712831495551344672015122432 rfl
  have hBridge85 : (rup ((q11EdgeS000G021082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082P08AtanValue.hi))) = N3.frac (-1022295198195) 1099511627776 := root129_rup_cert (-1022295198195 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G021082P08.g.lo = N3.frac (-1022295200183) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-1022295200183 : Int) * 1099511627776 = (-1022295200183 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G021082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082P08AtanValue.lo))) = q11EdgeS000G021082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G021082P08.g.hi = N3.frac (-1022295198195) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-1022295198195 : Int) * 1099511627776 = (-1022295198195 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G021082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082P08AtanValue.hi))) = q11EdgeS000G021082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G021082P08.l.lo = N3.frac (159697211303) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (159697211303 : Int) * 1099511627776 = (159697211303 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P08LogValue.lo) = q11EdgeS000G021082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G021082P08.l.hi = N3.frac (79848606511) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (79848606511 : Int) * 549755813888 = (79848606511 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P08LogValue.hi) = q11EdgeS000G021082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G021082P08.a.lo = N3.frac (1691201457405) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1691201457405 : Int) * 1099511627776 = (1691201457405 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G021082P08AtanValue.lo = q11EdgeS000G021082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G021082P08.a.hi = N3.frac (1691201457407) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1691201457407 : Int) * 1099511627776 = (1691201457407 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G021082P08AtanValue.hi = q11EdgeS000G021082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G021082P08_exact : edge (q11EdgeS000G021082X - pinnedEdge 8) q11EdgeS000G021082Y = q11EdgeS000G021082P08 := by
  rw [q11EdgeS000G021082P08U_exact]
  exact q11EdgeS000G021082P08AtU_exact

end Li2Lean.P0.Q11Data
end
