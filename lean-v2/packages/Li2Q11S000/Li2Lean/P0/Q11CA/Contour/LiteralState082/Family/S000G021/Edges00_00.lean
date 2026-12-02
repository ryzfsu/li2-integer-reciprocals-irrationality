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
def q11EdgeS000G021082P00U : Rat := ((673840985617378417191 : Rat) / 312584993459824045000)
def q11EdgeS000G021082P00LogArgument : Rat := ((454200959586132260141761106283264444330481 : Rat) / 97709378136278240986551522360162025000000)
def q11EdgeS000G021082P00AtanArgument : Rat := ((673840985617378417191 : Rat) / 11801935787500000000)
theorem q11EdgeS000G021082P00U_exact : q11EdgeS000G021082X - pinnedEdge 0 = q11EdgeS000G021082P00U := by
  have hBridge1 : q11EdgeS000G021082X = N3.frac (751987233982334428441) (312584993459824045000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751987233982334428441 : Int) * 32 - (8 : Int) * 312584993459824045000) * (312584993459824045000 : Int) = (673840985617378417191 : Int) * 312584993459824045000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G021082X - pinnedEdge 0) = N3.frac (673840985617378417191) (312584993459824045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G021082P00U = N3.frac (673840985617378417191) (312584993459824045000) := rfl
  have hInt9 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (673840985617378417191 : Int) * 312584993459824045000 = (673840985617378417191 : Int) * 312584993459824045000 := rfl
  have hBridge12 : (q11EdgeS000G021082X - pinnedEdge 0) = q11EdgeS000G021082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G021082P00LogArgument_exact : q11EdgeS000G021082P00U ^ 2 + q11EdgeS000G021082Y ^ 2 = q11EdgeS000G021082P00LogArgument := by
  have hBridge1 : q11EdgeS000G021082P00U = N3.frac (673840985617378417191) (312584993459824045000) := rfl
  have hInt2 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97709378136278240986551522360162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (673840985617378417191 : Int) * (673840985617378417191 : Int) * (97709378136278240986551522360162025000000 : Int) = (454061673897799986896604856283264444330481 : Int) * 312584993459824045000 * 312584993459824045000 := rfl
  have hBridge6 : (q11EdgeS000G021082P00U * q11EdgeS000G021082P00U) = N3.frac (454061673897799986896604856283264444330481) (97709378136278240986551522360162025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P00U ^ 2) = (q11EdgeS000G021082P00U * q11EdgeS000G021082P00U) := pow_two q11EdgeS000G021082P00U
  have hBridge8 : (q11EdgeS000G021082P00U ^ 2) = N3.frac (454061673897799986896604856283264444330481) (97709378136278240986551522360162025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((454061673897799986896604856283264444330481 : Int) * 3908375125451129639462060894406481 + (5571427533290929806250000000000 : Int) * 97709378136278240986551522360162025000000) * (97709378136278240986551522360162025000000 : Int) = (454200959586132260141761106283264444330481 : Int) * 97709378136278240986551522360162025000000 * 3908375125451129639462060894406481 := rfl
  have hBridge21 : ((q11EdgeS000G021082P00U ^ 2) + (q11EdgeS000G021082Y ^ 2)) = N3.frac (454200959586132260141761106283264444330481) (97709378136278240986551522360162025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G021082P00LogArgument = N3.frac (454200959586132260141761106283264444330481) (97709378136278240986551522360162025000000) := rfl
  have hInt23 : (97709378136278240986551522360162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97709378136278240986551522360162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (454200959586132260141761106283264444330481 : Int) * 97709378136278240986551522360162025000000 = (454200959586132260141761106283264444330481 : Int) * 97709378136278240986551522360162025000000 := rfl
  have hBridge26 : ((q11EdgeS000G021082P00U ^ 2) + (q11EdgeS000G021082Y ^ 2)) = q11EdgeS000G021082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G021082P00AtanArgument_exact : q11EdgeS000G021082P00U / q11EdgeS000G021082Y = q11EdgeS000G021082P00AtanArgument := by
  have hBridge1 : q11EdgeS000G021082P00U = N3.frac (673840985617378417191) (312584993459824045000) := rfl
  have hBridge2 : q11EdgeS000G021082Y = N3.frac (2360387157500000) (62516998691964809) := rfl
  have hInt3 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62516998691964809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11801935787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2360387157500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (673840985617378417191 : Int) * 62516998691964809 * (11801935787500000000 : Int) = (673840985617378417191 : Int) * 312584993459824045000 * (2360387157500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G021082P00U / q11EdgeS000G021082Y) = N3.frac (673840985617378417191) (11801935787500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G021082P00AtanArgument = N3.frac (673840985617378417191) (11801935787500000000) := rfl
  have hInt10 : (11801935787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (11801935787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (673840985617378417191 : Int) * 11801935787500000000 = (673840985617378417191 : Int) * 11801935787500000000 := rfl
  have hBridge13 : (q11EdgeS000G021082P00U / q11EdgeS000G021082Y) = q11EdgeS000G021082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G021082P00LogK : Int := 2
def q11EdgeS000G021082P00LogDown : Rat := ((1277766898985 : Rat) / 1099511627776)
def q11EdgeS000G021082P00LogUp : Rat := ((638883449493 : Rat) / 549755813888)
def q11EdgeS000G021082P00LogY : Rat := ((178255271209 : Rat) / 2377278526761)
theorem q11EdgeS000G021082P00LogK_exact : logRed q11EdgeS000G021082P00LogArgument = q11EdgeS000G021082P00LogK := by
  have hBridge1 : q11EdgeS000G021082P00LogArgument = N3.frac (454200959586132260141761106283264444330481) (97709378136278240986551522360162025000000) := rfl
  have hInt2 : (97709378136278240986551522360162025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3657332230204553296524033818991152467921 : Int) * 454200959586132260141761106283264444330481 + (-17001068271740728926366024113656889351427 : Int) * 97709378136278240986551522360162025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G021082P00LogArgument.num = (454200959586132260141761106283264444330481 : Int) ∧ q11EdgeS000G021082P00LogArgument.den = (97709378136278240986551522360162025000000 : Nat) := N3.canonical hInt2 (3657332230204553296524033818991152467921) (-17001068271740728926366024113656889351427) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 454200959586132260141761106283264444330481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (454200959586132260141761106283264444330481 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 454200959586132260141761106283264444330481 = 138 := N3.log2 hInt5 hInt6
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
  have hInt21 : (454200959586132260141761106283264444330481 : Int) * 1 * (390837512545112963946206089440648100000000 : Int) = (454200959586132260141761106283264444330481 : Int) * 97709378136278240986551522360162025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G021082P00LogArgument / pow2z (2 : Int)) = N3.frac (454200959586132260141761106283264444330481) (390837512545112963946206089440648100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (454200959586132260141761106283264444330481 : Int) * 3 ≤ (4 : Int) * 390837512545112963946206089440648100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 200747171422055075359541038912799067008557 rfl
  have hBridge42 : (q11EdgeS000G021082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (390837512545112963946206089440648100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390837512545112963946206089440648099999999 rfl
  have hInt45 : (2 : Int) * 390837512545112963946206089440648100000000 ≤ (454200959586132260141761106283264444330481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 580927853668170852532871139968497132991443 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G021082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 136 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G021082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G021082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 454200959586132260141761106283264444330481 : Int) - (Nat.log2 97709378136278240986551522360162025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G021082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G021082P00LogDown_exact : rdn (q11EdgeS000G021082P00LogArgument / pow2z q11EdgeS000G021082P00LogK) = q11EdgeS000G021082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G021082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G021082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G021082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P00LogArgument = N3.frac (454200959586132260141761106283264444330481) (97709378136278240986551522360162025000000) := rfl
  have hInt10 : (97709378136278240986551522360162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (390837512545112963946206089440648100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (454200959586132260141761106283264444330481 : Int) * 1 * (390837512545112963946206089440648100000000 : Int) = (454200959586132260141761106283264444330481 : Int) * 97709378136278240986551522360162025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082P00LogArgument / pow2z q11EdgeS000G021082P00LogK) = N3.frac (454200959586132260141761106283264444330481) (390837512545112963946206089440648100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (390837512545112963946206089440648100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1277766898985 : Int) * 390837512545112963946206089440648100000000 ≤ (454200959586132260141761106283264444330481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 189445766427775224538154587239120303040256 rfl
  have hInt18 : (454200959586132260141761106283264444330481 : Int) * 1099511627776 < ((1277766898985 : Int)+1) * 390837512545112963946206089440648100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201391746117337739408051502201527796959743 rfl
  have hBridge19 : (rdn (q11EdgeS000G021082P00LogArgument / pow2z q11EdgeS000G021082P00LogK)) = N3.frac (1277766898985) 1099511627776 := root129_rdn_cert (1277766898985 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G021082P00LogDown = N3.frac (1277766898985) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1277766898985 : Int) * 1099511627776 = (1277766898985 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G021082P00LogArgument / pow2z q11EdgeS000G021082P00LogK)) = q11EdgeS000G021082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G021082P00LogUp_exact : rup (q11EdgeS000G021082P00LogArgument / pow2z q11EdgeS000G021082P00LogK) = q11EdgeS000G021082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G021082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G021082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G021082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P00LogArgument = N3.frac (454200959586132260141761106283264444330481) (97709378136278240986551522360162025000000) := rfl
  have hInt10 : (97709378136278240986551522360162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (390837512545112963946206089440648100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (454200959586132260141761106283264444330481 : Int) * 1 * (390837512545112963946206089440648100000000 : Int) = (454200959586132260141761106283264444330481 : Int) * 97709378136278240986551522360162025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082P00LogArgument / pow2z q11EdgeS000G021082P00LogK) = N3.frac (454200959586132260141761106283264444330481) (390837512545112963946206089440648100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (390837512545112963946206089440648100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1277766898986 : Int)-1) * 390837512545112963946206089440648100000000 < (454200959586132260141761106283264444330481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 189445766427775224538154587239120303040255 rfl
  have hInt18 : (454200959586132260141761106283264444330481 : Int) * 1099511627776 ≤ (1277766898986 : Int) * 390837512545112963946206089440648100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 201391746117337739408051502201527796959744 rfl
  have hBridge19 : (rup (q11EdgeS000G021082P00LogArgument / pow2z q11EdgeS000G021082P00LogK)) = N3.frac (1277766898986) 1099511627776 := root129_rup_cert (1277766898986 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G021082P00LogUp = N3.frac (638883449493) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1277766898986 : Int) * 549755813888 = (638883449493 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G021082P00LogArgument / pow2z q11EdgeS000G021082P00LogK)) = q11EdgeS000G021082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G021082P00LogY_exact : logCoordinate q11EdgeS000G021082P00LogDown = q11EdgeS000G021082P00LogY := by
  have hBridge1 : q11EdgeS000G021082P00LogDown = N3.frac (1277766898985) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1277766898985 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (178255271209 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G021082P00LogDown - (1 : Rat)) = N3.frac (178255271209) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1277766898985 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2377278526761 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G021082P00LogDown + (1 : Rat)) = N3.frac (2377278526761) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2377278526761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2377278526761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (178255271209 : Int) * 1099511627776 * (2377278526761 : Int) = (178255271209 : Int) * 1099511627776 * (2377278526761 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G021082P00LogDown - (1 : Rat)) / (q11EdgeS000G021082P00LogDown + (1 : Rat))) = N3.frac (178255271209) (2377278526761) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G021082P00LogDown = ((q11EdgeS000G021082P00LogDown - (1 : Rat)) / (q11EdgeS000G021082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G021082P00LogDown = N3.frac (178255271209) (2377278526761) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G021082P00LogY = N3.frac (178255271209) (2377278526761) := rfl
  have hInt23 : (2377278526761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2377278526761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (178255271209 : Int) * 2377278526761 = (178255271209 : Int) * 2377278526761 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G021082P00LogDown = q11EdgeS000G021082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G021082P00LogH0 : Rat := ((2223705784989727395632467632578821779752212942722963615663535372677970667958728952602445081068786143235757322595171394908584652 : Rat) / 2219531969198834238340505958756806067242866409974862373799682910211833080009370975313882200762054294901538192652811677018146385)
def q11EdgeS000G021082P00LogH1 : Rat := ((131355576620341037812291657942383920257350226081542548811236079453504709569102332779595825308336466507 : Rat) / 392736503884383702018565061728898630326625386481367668945311934148845327285804447078095441386453109185)
def q11EdgeS000G021082P00LogH2 : Rat := ((13954664744115365179798363667699323458053757759724489624366073254258362246752 : Rat) / 69493011870878325960589607651537575986131296741602067377708147454263415655985)
def q11EdgeS000G021082P00LogH3 : Rat := ((352871583178150598800593762111902529553738022571031 : Rat) / 2459297086530927643851975390747653023709730453861357)
def q11EdgeS000G021082P00LogH4 : Rat := ((6939106623023622647061940 : Rat) / 62165985131788456524662331)
def q11EdgeS000G021082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G021082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G021082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G021082P00LogP1 : Rat := ((31774941713794144321681 : Rat) / 5651453193798950593151121)
def q11EdgeS000G021082P00LogP2 : Rat := ((1009646920915015153435878059562764175606665761 : Rat) / 31938923201700359011064615464255234074152343556641)
def q11EdgeS000G021082P00LogP3 : Rat := ((32081472063586332496084141986455545463206402841730311340431432664241 : Rat) / 180501329534748898598934045848149548015925446082083291890151032348736144561)
def q11EdgeS000G021082P00LogP4 : Rat := ((1019386904913170863676976131683526261085539667425717112635593622079125936347867695569709121 : Rat) / 1020094815284113511736532627867269169679546458393162776481329699087909941002089472930118029575202881)
def q11EdgeS000G021082P00LogP5 : Rat := ((32390959487421017841478549566073864639890884334773492017128257598587763872582841450193487021688403531747023752401 : Rat) / 5765018101815153865819495996770924849981471194739902269609566000550215792232132403412681040940400765978021279617692667579601)
def q11EdgeS000G021082P00LogP6 : Rat := ((1029220849766670295154848701867562072716446050542240845575615106579097536730534859567957341023314466166327838951831363729654087440106081 : Rat) / 32580729963812015042744051070648897557928595922929496870396841944640654201347209725516336503612180453901452369741103675957962576967572427270689882721)
theorem q11EdgeS000G021082P00LogH6_exact : hsum (q11EdgeS000G021082P00LogY ^ 2) 6 0 = q11EdgeS000G021082P00LogH6 := by
  have hBridge1 : q11EdgeS000G021082P00LogY = N3.frac (178255271209) (2377278526761) := rfl
  have hInt2 : (2377278526761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377278526761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5651453193798950593151121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178255271209 : Int) * (178255271209 : Int) * (5651453193798950593151121 : Int) = (31774941713794144321681 : Int) * 2377278526761 * 2377278526761 := rfl
  have hBridge6 : (q11EdgeS000G021082P00LogY * q11EdgeS000G021082P00LogY) = N3.frac (31774941713794144321681) (5651453193798950593151121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P00LogY ^ 2) = (q11EdgeS000G021082P00LogY * q11EdgeS000G021082P00LogY) := pow_two q11EdgeS000G021082P00LogY
  have hBridge8 : (q11EdgeS000G021082P00LogY ^ 2) = N3.frac (31774941713794144321681) (5651453193798950593151121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G021082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G021082P00LogH5_exact : hsum (q11EdgeS000G021082P00LogY ^ 2) 5 1 = q11EdgeS000G021082P00LogH5 := by
  have hBridge1 : q11EdgeS000G021082P00LogY = N3.frac (178255271209) (2377278526761) := rfl
  have hInt2 : (2377278526761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377278526761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5651453193798950593151121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178255271209 : Int) * (178255271209 : Int) * (5651453193798950593151121 : Int) = (31774941713794144321681 : Int) * 2377278526761 * 2377278526761 := rfl
  have hBridge6 : (q11EdgeS000G021082P00LogY * q11EdgeS000G021082P00LogY) = N3.frac (31774941713794144321681) (5651453193798950593151121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P00LogY ^ 2) = (q11EdgeS000G021082P00LogY * q11EdgeS000G021082P00LogY) := pow_two q11EdgeS000G021082P00LogY
  have hBridge8 : (q11EdgeS000G021082P00LogY ^ 2) = N3.frac (31774941713794144321681) (5651453193798950593151121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5651453193798950593151121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31774941713794144321681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5651453193798950593151121 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G021082P00LogY ^ 2) * q11EdgeS000G021082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G021082P00LogY ^ 2) * q11EdgeS000G021082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G021082P00LogY ^ 2) * q11EdgeS000G021082P00LogH6)) = q11EdgeS000G021082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082P00LogY ^ 2) 5 0 q11EdgeS000G021082P00LogH6 q11EdgeS000G021082P00LogH5 q11EdgeS000G021082P00LogH6_exact hBridge32
theorem q11EdgeS000G021082P00LogH4_exact : hsum (q11EdgeS000G021082P00LogY ^ 2) 4 2 = q11EdgeS000G021082P00LogH4 := by
  have hBridge1 : q11EdgeS000G021082P00LogY = N3.frac (178255271209) (2377278526761) := rfl
  have hInt2 : (2377278526761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377278526761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5651453193798950593151121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178255271209 : Int) * (178255271209 : Int) * (5651453193798950593151121 : Int) = (31774941713794144321681 : Int) * 2377278526761 * 2377278526761 := rfl
  have hBridge6 : (q11EdgeS000G021082P00LogY * q11EdgeS000G021082P00LogY) = N3.frac (31774941713794144321681) (5651453193798950593151121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P00LogY ^ 2) = (q11EdgeS000G021082P00LogY * q11EdgeS000G021082P00LogY) := pow_two q11EdgeS000G021082P00LogY
  have hBridge8 : (q11EdgeS000G021082P00LogY ^ 2) = N3.frac (31774941713794144321681) (5651453193798950593151121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P00LogH4 = N3.frac (6939106623023622647061940) (62165985131788456524662331) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5651453193798950593151121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62165985131788456524662331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31774941713794144321681 : Int) * (1 : Int) * (62165985131788456524662331 : Int) = (31774941713794144321681 : Int) * 5651453193798950593151121 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G021082P00LogY ^ 2) * q11EdgeS000G021082P00LogH5) = N3.frac (31774941713794144321681) (62165985131788456524662331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62165985131788456524662331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (62165985131788456524662331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62165985131788456524662331 + (31774941713794144321681 : Int) * 9) * (62165985131788456524662331 : Int) = (6939106623023622647061940 : Int) * 9 * 62165985131788456524662331 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G021082P00LogY ^ 2) * q11EdgeS000G021082P00LogH5)) = N3.frac (6939106623023622647061940) (62165985131788456524662331) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (62165985131788456524662331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (62165985131788456524662331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6939106623023622647061940 : Int) * 62165985131788456524662331 = (6939106623023622647061940 : Int) * 62165985131788456524662331 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G021082P00LogY ^ 2) * q11EdgeS000G021082P00LogH5)) = q11EdgeS000G021082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082P00LogY ^ 2) 4 1 q11EdgeS000G021082P00LogH5 q11EdgeS000G021082P00LogH4 q11EdgeS000G021082P00LogH5_exact hBridge32
theorem q11EdgeS000G021082P00LogH3_exact : hsum (q11EdgeS000G021082P00LogY ^ 2) 3 3 = q11EdgeS000G021082P00LogH3 := by
  have hBridge1 : q11EdgeS000G021082P00LogY = N3.frac (178255271209) (2377278526761) := rfl
  have hInt2 : (2377278526761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377278526761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5651453193798950593151121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178255271209 : Int) * (178255271209 : Int) * (5651453193798950593151121 : Int) = (31774941713794144321681 : Int) * 2377278526761 * 2377278526761 := rfl
  have hBridge6 : (q11EdgeS000G021082P00LogY * q11EdgeS000G021082P00LogY) = N3.frac (31774941713794144321681) (5651453193798950593151121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P00LogY ^ 2) = (q11EdgeS000G021082P00LogY * q11EdgeS000G021082P00LogY) := pow_two q11EdgeS000G021082P00LogY
  have hBridge8 : (q11EdgeS000G021082P00LogY ^ 2) = N3.frac (31774941713794144321681) (5651453193798950593151121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P00LogH3 = N3.frac (352871583178150598800593762111902529553738022571031) (2459297086530927643851975390747653023709730453861357) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082P00LogH4 = N3.frac (6939106623023622647061940) (62165985131788456524662331) := rfl
  have hInt19 : (5651453193798950593151121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (62165985131788456524662331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (351328155218703949121710770106807574815675779123051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31774941713794144321681 : Int) * (6939106623023622647061940 : Int) * (351328155218703949121710770106807574815675779123051 : Int) = (220489708492378525554713143584993534008891921140 : Int) * 5651453193798950593151121 * 62165985131788456524662331 := rfl
  have hBridge23 : ((q11EdgeS000G021082P00LogY ^ 2) * q11EdgeS000G021082P00LogH4) = N3.frac (220489708492378525554713143584993534008891921140) (351328155218703949121710770106807574815675779123051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (351328155218703949121710770106807574815675779123051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2459297086530927643851975390747653023709730453861357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 351328155218703949121710770106807574815675779123051 + (220489708492378525554713143584993534008891921140 : Int) * 7) * (2459297086530927643851975390747653023709730453861357 : Int) = (352871583178150598800593762111902529553738022571031 : Int) * 7 * 351328155218703949121710770106807574815675779123051 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G021082P00LogY ^ 2) * q11EdgeS000G021082P00LogH4)) = N3.frac (352871583178150598800593762111902529553738022571031) (2459297086530927643851975390747653023709730453861357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2459297086530927643851975390747653023709730453861357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2459297086530927643851975390747653023709730453861357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (352871583178150598800593762111902529553738022571031 : Int) * 2459297086530927643851975390747653023709730453861357 = (352871583178150598800593762111902529553738022571031 : Int) * 2459297086530927643851975390747653023709730453861357 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G021082P00LogY ^ 2) * q11EdgeS000G021082P00LogH4)) = q11EdgeS000G021082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082P00LogY ^ 2) 3 2 q11EdgeS000G021082P00LogH4 q11EdgeS000G021082P00LogH3 q11EdgeS000G021082P00LogH4_exact hBridge32
theorem q11EdgeS000G021082P00LogH2_exact : hsum (q11EdgeS000G021082P00LogY ^ 2) 2 4 = q11EdgeS000G021082P00LogH2 := by
  have hBridge1 : q11EdgeS000G021082P00LogY = N3.frac (178255271209) (2377278526761) := rfl
  have hInt2 : (2377278526761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377278526761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5651453193798950593151121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178255271209 : Int) * (178255271209 : Int) * (5651453193798950593151121 : Int) = (31774941713794144321681 : Int) * 2377278526761 * 2377278526761 := rfl
  have hBridge6 : (q11EdgeS000G021082P00LogY * q11EdgeS000G021082P00LogY) = N3.frac (31774941713794144321681) (5651453193798950593151121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P00LogY ^ 2) = (q11EdgeS000G021082P00LogY * q11EdgeS000G021082P00LogY) := pow_two q11EdgeS000G021082P00LogY
  have hBridge8 : (q11EdgeS000G021082P00LogY ^ 2) = N3.frac (31774941713794144321681) (5651453193798950593151121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P00LogH2 = N3.frac (13954664744115365179798363667699323458053757759724489624366073254258362246752) (69493011870878325960589607651537575986131296741602067377708147454263415655985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082P00LogH3 = N3.frac (352871583178150598800593762111902529553738022571031) (2459297086530927643851975390747653023709730453861357) := rfl
  have hInt19 : (5651453193798950593151121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2459297086530927643851975390747653023709730453861357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13898602374175665192117921530307515197226259348320413475541629490852683131197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31774941713794144321681 : Int) * (352871583178150598800593762111902529553738022571031 : Int) * (13898602374175665192117921530307515197226259348320413475541629490852683131197 : Int) = (11212473987939997536088427478361652165499682280815229764888752681135823111 : Int) * 5651453193798950593151121 * 2459297086530927643851975390747653023709730453861357 := rfl
  have hBridge23 : ((q11EdgeS000G021082P00LogY ^ 2) * q11EdgeS000G021082P00LogH3) = N3.frac (11212473987939997536088427478361652165499682280815229764888752681135823111) (13898602374175665192117921530307515197226259348320413475541629490852683131197) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13898602374175665192117921530307515197226259348320413475541629490852683131197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (69493011870878325960589607651537575986131296741602067377708147454263415655985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13898602374175665192117921530307515197226259348320413475541629490852683131197 + (11212473987939997536088427478361652165499682280815229764888752681135823111 : Int) * 5) * (69493011870878325960589607651537575986131296741602067377708147454263415655985 : Int) = (13954664744115365179798363667699323458053757759724489624366073254258362246752 : Int) * 5 * 13898602374175665192117921530307515197226259348320413475541629490852683131197 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G021082P00LogY ^ 2) * q11EdgeS000G021082P00LogH3)) = N3.frac (13954664744115365179798363667699323458053757759724489624366073254258362246752) (69493011870878325960589607651537575986131296741602067377708147454263415655985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (69493011870878325960589607651537575986131296741602067377708147454263415655985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (69493011870878325960589607651537575986131296741602067377708147454263415655985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13954664744115365179798363667699323458053757759724489624366073254258362246752 : Int) * 69493011870878325960589607651537575986131296741602067377708147454263415655985 = (13954664744115365179798363667699323458053757759724489624366073254258362246752 : Int) * 69493011870878325960589607651537575986131296741602067377708147454263415655985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G021082P00LogY ^ 2) * q11EdgeS000G021082P00LogH3)) = q11EdgeS000G021082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082P00LogY ^ 2) 2 3 q11EdgeS000G021082P00LogH3 q11EdgeS000G021082P00LogH2 q11EdgeS000G021082P00LogH3_exact hBridge32
theorem q11EdgeS000G021082P00LogH1_exact : hsum (q11EdgeS000G021082P00LogY ^ 2) 1 5 = q11EdgeS000G021082P00LogH1 := by
  have hBridge1 : q11EdgeS000G021082P00LogY = N3.frac (178255271209) (2377278526761) := rfl
  have hInt2 : (2377278526761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377278526761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5651453193798950593151121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178255271209 : Int) * (178255271209 : Int) * (5651453193798950593151121 : Int) = (31774941713794144321681 : Int) * 2377278526761 * 2377278526761 := rfl
  have hBridge6 : (q11EdgeS000G021082P00LogY * q11EdgeS000G021082P00LogY) = N3.frac (31774941713794144321681) (5651453193798950593151121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P00LogY ^ 2) = (q11EdgeS000G021082P00LogY * q11EdgeS000G021082P00LogY) := pow_two q11EdgeS000G021082P00LogY
  have hBridge8 : (q11EdgeS000G021082P00LogY ^ 2) = N3.frac (31774941713794144321681) (5651453193798950593151121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P00LogH1 = N3.frac (131355576620341037812291657942383920257350226081542548811236079453504709569102332779595825308336466507) (392736503884383702018565061728898630326625386481367668945311934148845327285804447078095441386453109185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082P00LogH2 = N3.frac (13954664744115365179798363667699323458053757759724489624366073254258362246752) (69493011870878325960589607651537575986131296741602067377708147454263415655985) := rfl
  have hInt19 : (5651453193798950593151121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (69493011870878325960589607651537575986131296741602067377708147454263415655985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (392736503884383702018565061728898630326625386481367668945311934148845327285804447078095441386453109185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31774941713794144321681 : Int) * (13954664744115365179798363667699323458053757759724489624366073254258362246752 : Int) * (392736503884383702018565061728898630326625386481367668945311934148845327285804447078095441386453109185 : Int) = (443408658879803806103304032751043481808430587753325829465434737222933807167517086897344846185430112 : Int) * 5651453193798950593151121 * 69493011870878325960589607651537575986131296741602067377708147454263415655985 := rfl
  have hBridge23 : ((q11EdgeS000G021082P00LogY ^ 2) * q11EdgeS000G021082P00LogH2) = N3.frac (443408658879803806103304032751043481808430587753325829465434737222933807167517086897344846185430112) (392736503884383702018565061728898630326625386481367668945311934148845327285804447078095441386453109185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (392736503884383702018565061728898630326625386481367668945311934148845327285804447078095441386453109185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (392736503884383702018565061728898630326625386481367668945311934148845327285804447078095441386453109185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 392736503884383702018565061728898630326625386481367668945311934148845327285804447078095441386453109185 + (443408658879803806103304032751043481808430587753325829465434737222933807167517086897344846185430112 : Int) * 3) * (392736503884383702018565061728898630326625386481367668945311934148845327285804447078095441386453109185 : Int) = (131355576620341037812291657942383920257350226081542548811236079453504709569102332779595825308336466507 : Int) * 3 * 392736503884383702018565061728898630326625386481367668945311934148845327285804447078095441386453109185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G021082P00LogY ^ 2) * q11EdgeS000G021082P00LogH2)) = N3.frac (131355576620341037812291657942383920257350226081542548811236079453504709569102332779595825308336466507) (392736503884383702018565061728898630326625386481367668945311934148845327285804447078095441386453109185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (392736503884383702018565061728898630326625386481367668945311934148845327285804447078095441386453109185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (392736503884383702018565061728898630326625386481367668945311934148845327285804447078095441386453109185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (131355576620341037812291657942383920257350226081542548811236079453504709569102332779595825308336466507 : Int) * 392736503884383702018565061728898630326625386481367668945311934148845327285804447078095441386453109185 = (131355576620341037812291657942383920257350226081542548811236079453504709569102332779595825308336466507 : Int) * 392736503884383702018565061728898630326625386481367668945311934148845327285804447078095441386453109185 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G021082P00LogY ^ 2) * q11EdgeS000G021082P00LogH2)) = q11EdgeS000G021082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082P00LogY ^ 2) 1 4 q11EdgeS000G021082P00LogH2 q11EdgeS000G021082P00LogH1 q11EdgeS000G021082P00LogH2_exact hBridge32
theorem q11EdgeS000G021082P00LogH0_exact : hsum (q11EdgeS000G021082P00LogY ^ 2) 0 6 = q11EdgeS000G021082P00LogH0 := by
  have hBridge1 : q11EdgeS000G021082P00LogY = N3.frac (178255271209) (2377278526761) := rfl
  have hInt2 : (2377278526761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377278526761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5651453193798950593151121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178255271209 : Int) * (178255271209 : Int) * (5651453193798950593151121 : Int) = (31774941713794144321681 : Int) * 2377278526761 * 2377278526761 := rfl
  have hBridge6 : (q11EdgeS000G021082P00LogY * q11EdgeS000G021082P00LogY) = N3.frac (31774941713794144321681) (5651453193798950593151121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P00LogY ^ 2) = (q11EdgeS000G021082P00LogY * q11EdgeS000G021082P00LogY) := pow_two q11EdgeS000G021082P00LogY
  have hBridge8 : (q11EdgeS000G021082P00LogY ^ 2) = N3.frac (31774941713794144321681) (5651453193798950593151121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P00LogH0 = N3.frac (2223705784989727395632467632578821779752212942722963615663535372677970667958728952602445081068786143235757322595171394908584652) (2219531969198834238340505958756806067242866409974862373799682910211833080009370975313882200762054294901538192652811677018146385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082P00LogH1 = N3.frac (131355576620341037812291657942383920257350226081542548811236079453504709569102332779595825308336466507) (392736503884383702018565061728898630326625386481367668945311934148845327285804447078095441386453109185) := rfl
  have hInt19 : (5651453193798950593151121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (392736503884383702018565061728898630326625386481367668945311934148845327285804447078095441386453109185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2219531969198834238340505958756806067242866409974862373799682910211833080009370975313882200762054294901538192652811677018146385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31774941713794144321681 : Int) * (131355576620341037812291657942383920257350226081542548811236079453504709569102332779595825308336466507 : Int) * (2219531969198834238340505958756806067242866409974862373799682910211833080009370975313882200762054294901538192652811677018146385 : Int) = (4173815790893157291961673822015712509346532748101241863852462466137587949357977288562880306731848334219129942359717890438267 : Int) * 5651453193798950593151121 * 392736503884383702018565061728898630326625386481367668945311934148845327285804447078095441386453109185 := rfl
  have hBridge23 : ((q11EdgeS000G021082P00LogY ^ 2) * q11EdgeS000G021082P00LogH1) = N3.frac (4173815790893157291961673822015712509346532748101241863852462466137587949357977288562880306731848334219129942359717890438267) (2219531969198834238340505958756806067242866409974862373799682910211833080009370975313882200762054294901538192652811677018146385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2219531969198834238340505958756806067242866409974862373799682910211833080009370975313882200762054294901538192652811677018146385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2219531969198834238340505958756806067242866409974862373799682910211833080009370975313882200762054294901538192652811677018146385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2219531969198834238340505958756806067242866409974862373799682910211833080009370975313882200762054294901538192652811677018146385 + (4173815790893157291961673822015712509346532748101241863852462466137587949357977288562880306731848334219129942359717890438267 : Int) * 1) * (2219531969198834238340505958756806067242866409974862373799682910211833080009370975313882200762054294901538192652811677018146385 : Int) = (2223705784989727395632467632578821779752212942722963615663535372677970667958728952602445081068786143235757322595171394908584652 : Int) * 1 * 2219531969198834238340505958756806067242866409974862373799682910211833080009370975313882200762054294901538192652811677018146385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G021082P00LogY ^ 2) * q11EdgeS000G021082P00LogH1)) = N3.frac (2223705784989727395632467632578821779752212942722963615663535372677970667958728952602445081068786143235757322595171394908584652) (2219531969198834238340505958756806067242866409974862373799682910211833080009370975313882200762054294901538192652811677018146385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2219531969198834238340505958756806067242866409974862373799682910211833080009370975313882200762054294901538192652811677018146385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2219531969198834238340505958756806067242866409974862373799682910211833080009370975313882200762054294901538192652811677018146385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2223705784989727395632467632578821779752212942722963615663535372677970667958728952602445081068786143235757322595171394908584652 : Int) * 2219531969198834238340505958756806067242866409974862373799682910211833080009370975313882200762054294901538192652811677018146385 = (2223705784989727395632467632578821779752212942722963615663535372677970667958728952602445081068786143235757322595171394908584652 : Int) * 2219531969198834238340505958756806067242866409974862373799682910211833080009370975313882200762054294901538192652811677018146385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G021082P00LogY ^ 2) * q11EdgeS000G021082P00LogH1)) = q11EdgeS000G021082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082P00LogY ^ 2) 0 5 q11EdgeS000G021082P00LogH1 q11EdgeS000G021082P00LogH0 q11EdgeS000G021082P00LogH1_exact hBridge32
theorem q11EdgeS000G021082P00LogP0_exact : (q11EdgeS000G021082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G021082P00LogP0 := by
  have hBridge1 : q11EdgeS000G021082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G021082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G021082P00LogP1_exact : (q11EdgeS000G021082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G021082P00LogP1 := by
  have hBridge1 : q11EdgeS000G021082P00LogP1 = N3.frac (31774941713794144321681) (5651453193798950593151121) := rfl
  have hBridge2 : q11EdgeS000G021082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G021082P00LogY = N3.frac (178255271209) (2377278526761) := rfl
  have hInt4 : (2377278526761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377278526761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5651453193798950593151121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178255271209 : Int) * (178255271209 : Int) * (5651453193798950593151121 : Int) = (31774941713794144321681 : Int) * 2377278526761 * 2377278526761 := rfl
  have hBridge8 : (q11EdgeS000G021082P00LogY * q11EdgeS000G021082P00LogY) = N3.frac (31774941713794144321681) (5651453193798950593151121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P00LogY ^ 2) = (q11EdgeS000G021082P00LogY * q11EdgeS000G021082P00LogY) := pow_two q11EdgeS000G021082P00LogY
  have hBridge10 : (q11EdgeS000G021082P00LogY ^ 2) = N3.frac (31774941713794144321681) (5651453193798950593151121) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5651453193798950593151121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5651453193798950593151121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (31774941713794144321681 : Int) * (5651453193798950593151121 : Int) = (31774941713794144321681 : Int) * 1 * 5651453193798950593151121 := rfl
  have hBridge15 : (q11EdgeS000G021082P00LogP0 * (q11EdgeS000G021082P00LogY ^ 2)) = N3.frac (31774941713794144321681) (5651453193798950593151121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5651453193798950593151121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5651453193798950593151121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31774941713794144321681 : Int) * 5651453193798950593151121 = (31774941713794144321681 : Int) * 5651453193798950593151121 := rfl
  have hBridge19 : (q11EdgeS000G021082P00LogP0 * (q11EdgeS000G021082P00LogY ^ 2)) = q11EdgeS000G021082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P00LogY ^ 2) 0 q11EdgeS000G021082P00LogP0 q11EdgeS000G021082P00LogP1 q11EdgeS000G021082P00LogP0_exact hBridge19
theorem q11EdgeS000G021082P00LogP2_exact : (q11EdgeS000G021082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G021082P00LogP2 := by
  have hBridge1 : q11EdgeS000G021082P00LogP2 = N3.frac (1009646920915015153435878059562764175606665761) (31938923201700359011064615464255234074152343556641) := rfl
  have hBridge2 : q11EdgeS000G021082P00LogP1 = N3.frac (31774941713794144321681) (5651453193798950593151121) := rfl
  have hBridge3 : q11EdgeS000G021082P00LogY = N3.frac (178255271209) (2377278526761) := rfl
  have hInt4 : (2377278526761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377278526761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5651453193798950593151121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178255271209 : Int) * (178255271209 : Int) * (5651453193798950593151121 : Int) = (31774941713794144321681 : Int) * 2377278526761 * 2377278526761 := rfl
  have hBridge8 : (q11EdgeS000G021082P00LogY * q11EdgeS000G021082P00LogY) = N3.frac (31774941713794144321681) (5651453193798950593151121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P00LogY ^ 2) = (q11EdgeS000G021082P00LogY * q11EdgeS000G021082P00LogY) := pow_two q11EdgeS000G021082P00LogY
  have hBridge10 : (q11EdgeS000G021082P00LogY ^ 2) = N3.frac (31774941713794144321681) (5651453193798950593151121) := hBridge9.trans hBridge8
  have hInt11 : (5651453193798950593151121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5651453193798950593151121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31938923201700359011064615464255234074152343556641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31774941713794144321681 : Int) * (31774941713794144321681 : Int) * (31938923201700359011064615464255234074152343556641 : Int) = (1009646920915015153435878059562764175606665761 : Int) * 5651453193798950593151121 * 5651453193798950593151121 := rfl
  have hBridge15 : (q11EdgeS000G021082P00LogP1 * (q11EdgeS000G021082P00LogY ^ 2)) = N3.frac (1009646920915015153435878059562764175606665761) (31938923201700359011064615464255234074152343556641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31938923201700359011064615464255234074152343556641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31938923201700359011064615464255234074152343556641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1009646920915015153435878059562764175606665761 : Int) * 31938923201700359011064615464255234074152343556641 = (1009646920915015153435878059562764175606665761 : Int) * 31938923201700359011064615464255234074152343556641 := rfl
  have hBridge19 : (q11EdgeS000G021082P00LogP1 * (q11EdgeS000G021082P00LogY ^ 2)) = q11EdgeS000G021082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P00LogY ^ 2) 1 q11EdgeS000G021082P00LogP1 q11EdgeS000G021082P00LogP2 q11EdgeS000G021082P00LogP1_exact hBridge19
theorem q11EdgeS000G021082P00LogP3_exact : (q11EdgeS000G021082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G021082P00LogP3 := by
  have hBridge1 : q11EdgeS000G021082P00LogP3 = N3.frac (32081472063586332496084141986455545463206402841730311340431432664241) (180501329534748898598934045848149548015925446082083291890151032348736144561) := rfl
  have hBridge2 : q11EdgeS000G021082P00LogP2 = N3.frac (1009646920915015153435878059562764175606665761) (31938923201700359011064615464255234074152343556641) := rfl
  have hBridge3 : q11EdgeS000G021082P00LogY = N3.frac (178255271209) (2377278526761) := rfl
  have hInt4 : (2377278526761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377278526761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5651453193798950593151121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178255271209 : Int) * (178255271209 : Int) * (5651453193798950593151121 : Int) = (31774941713794144321681 : Int) * 2377278526761 * 2377278526761 := rfl
  have hBridge8 : (q11EdgeS000G021082P00LogY * q11EdgeS000G021082P00LogY) = N3.frac (31774941713794144321681) (5651453193798950593151121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P00LogY ^ 2) = (q11EdgeS000G021082P00LogY * q11EdgeS000G021082P00LogY) := pow_two q11EdgeS000G021082P00LogY
  have hBridge10 : (q11EdgeS000G021082P00LogY ^ 2) = N3.frac (31774941713794144321681) (5651453193798950593151121) := hBridge9.trans hBridge8
  have hInt11 : (31938923201700359011064615464255234074152343556641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5651453193798950593151121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (180501329534748898598934045848149548015925446082083291890151032348736144561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1009646920915015153435878059562764175606665761 : Int) * (31774941713794144321681 : Int) * (180501329534748898598934045848149548015925446082083291890151032348736144561 : Int) = (32081472063586332496084141986455545463206402841730311340431432664241 : Int) * 31938923201700359011064615464255234074152343556641 * 5651453193798950593151121 := rfl
  have hBridge15 : (q11EdgeS000G021082P00LogP2 * (q11EdgeS000G021082P00LogY ^ 2)) = N3.frac (32081472063586332496084141986455545463206402841730311340431432664241) (180501329534748898598934045848149548015925446082083291890151032348736144561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (180501329534748898598934045848149548015925446082083291890151032348736144561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (180501329534748898598934045848149548015925446082083291890151032348736144561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32081472063586332496084141986455545463206402841730311340431432664241 : Int) * 180501329534748898598934045848149548015925446082083291890151032348736144561 = (32081472063586332496084141986455545463206402841730311340431432664241 : Int) * 180501329534748898598934045848149548015925446082083291890151032348736144561 := rfl
  have hBridge19 : (q11EdgeS000G021082P00LogP2 * (q11EdgeS000G021082P00LogY ^ 2)) = q11EdgeS000G021082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P00LogY ^ 2) 2 q11EdgeS000G021082P00LogP2 q11EdgeS000G021082P00LogP3 q11EdgeS000G021082P00LogP2_exact hBridge19
theorem q11EdgeS000G021082P00LogP4_exact : (q11EdgeS000G021082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G021082P00LogP4 := by
  have hBridge1 : q11EdgeS000G021082P00LogP4 = N3.frac (1019386904913170863676976131683526261085539667425717112635593622079125936347867695569709121) (1020094815284113511736532627867269169679546458393162776481329699087909941002089472930118029575202881) := rfl
  have hBridge2 : q11EdgeS000G021082P00LogP3 = N3.frac (32081472063586332496084141986455545463206402841730311340431432664241) (180501329534748898598934045848149548015925446082083291890151032348736144561) := rfl
  have hBridge3 : q11EdgeS000G021082P00LogY = N3.frac (178255271209) (2377278526761) := rfl
  have hInt4 : (2377278526761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377278526761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5651453193798950593151121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178255271209 : Int) * (178255271209 : Int) * (5651453193798950593151121 : Int) = (31774941713794144321681 : Int) * 2377278526761 * 2377278526761 := rfl
  have hBridge8 : (q11EdgeS000G021082P00LogY * q11EdgeS000G021082P00LogY) = N3.frac (31774941713794144321681) (5651453193798950593151121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P00LogY ^ 2) = (q11EdgeS000G021082P00LogY * q11EdgeS000G021082P00LogY) := pow_two q11EdgeS000G021082P00LogY
  have hBridge10 : (q11EdgeS000G021082P00LogY ^ 2) = N3.frac (31774941713794144321681) (5651453193798950593151121) := hBridge9.trans hBridge8
  have hInt11 : (180501329534748898598934045848149548015925446082083291890151032348736144561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5651453193798950593151121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1020094815284113511736532627867269169679546458393162776481329699087909941002089472930118029575202881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32081472063586332496084141986455545463206402841730311340431432664241 : Int) * (31774941713794144321681 : Int) * (1020094815284113511736532627867269169679546458393162776481329699087909941002089472930118029575202881 : Int) = (1019386904913170863676976131683526261085539667425717112635593622079125936347867695569709121 : Int) * 180501329534748898598934045848149548015925446082083291890151032348736144561 * 5651453193798950593151121 := rfl
  have hBridge15 : (q11EdgeS000G021082P00LogP3 * (q11EdgeS000G021082P00LogY ^ 2)) = N3.frac (1019386904913170863676976131683526261085539667425717112635593622079125936347867695569709121) (1020094815284113511736532627867269169679546458393162776481329699087909941002089472930118029575202881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1020094815284113511736532627867269169679546458393162776481329699087909941002089472930118029575202881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1020094815284113511736532627867269169679546458393162776481329699087909941002089472930118029575202881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1019386904913170863676976131683526261085539667425717112635593622079125936347867695569709121 : Int) * 1020094815284113511736532627867269169679546458393162776481329699087909941002089472930118029575202881 = (1019386904913170863676976131683526261085539667425717112635593622079125936347867695569709121 : Int) * 1020094815284113511736532627867269169679546458393162776481329699087909941002089472930118029575202881 := rfl
  have hBridge19 : (q11EdgeS000G021082P00LogP3 * (q11EdgeS000G021082P00LogY ^ 2)) = q11EdgeS000G021082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P00LogY ^ 2) 3 q11EdgeS000G021082P00LogP3 q11EdgeS000G021082P00LogP4 q11EdgeS000G021082P00LogP3_exact hBridge19
theorem q11EdgeS000G021082P00LogP5_exact : (q11EdgeS000G021082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G021082P00LogP5 := by
  have hBridge1 : q11EdgeS000G021082P00LogP5 = N3.frac (32390959487421017841478549566073864639890884334773492017128257598587763872582841450193487021688403531747023752401) (5765018101815153865819495996770924849981471194739902269609566000550215792232132403412681040940400765978021279617692667579601) := rfl
  have hBridge2 : q11EdgeS000G021082P00LogP4 = N3.frac (1019386904913170863676976131683526261085539667425717112635593622079125936347867695569709121) (1020094815284113511736532627867269169679546458393162776481329699087909941002089472930118029575202881) := rfl
  have hBridge3 : q11EdgeS000G021082P00LogY = N3.frac (178255271209) (2377278526761) := rfl
  have hInt4 : (2377278526761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377278526761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5651453193798950593151121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178255271209 : Int) * (178255271209 : Int) * (5651453193798950593151121 : Int) = (31774941713794144321681 : Int) * 2377278526761 * 2377278526761 := rfl
  have hBridge8 : (q11EdgeS000G021082P00LogY * q11EdgeS000G021082P00LogY) = N3.frac (31774941713794144321681) (5651453193798950593151121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P00LogY ^ 2) = (q11EdgeS000G021082P00LogY * q11EdgeS000G021082P00LogY) := pow_two q11EdgeS000G021082P00LogY
  have hBridge10 : (q11EdgeS000G021082P00LogY ^ 2) = N3.frac (31774941713794144321681) (5651453193798950593151121) := hBridge9.trans hBridge8
  have hInt11 : (1020094815284113511736532627867269169679546458393162776481329699087909941002089472930118029575202881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5651453193798950593151121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5765018101815153865819495996770924849981471194739902269609566000550215792232132403412681040940400765978021279617692667579601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1019386904913170863676976131683526261085539667425717112635593622079125936347867695569709121 : Int) * (31774941713794144321681 : Int) * (5765018101815153865819495996770924849981471194739902269609566000550215792232132403412681040940400765978021279617692667579601 : Int) = (32390959487421017841478549566073864639890884334773492017128257598587763872582841450193487021688403531747023752401 : Int) * 1020094815284113511736532627867269169679546458393162776481329699087909941002089472930118029575202881 * 5651453193798950593151121 := rfl
  have hBridge15 : (q11EdgeS000G021082P00LogP4 * (q11EdgeS000G021082P00LogY ^ 2)) = N3.frac (32390959487421017841478549566073864639890884334773492017128257598587763872582841450193487021688403531747023752401) (5765018101815153865819495996770924849981471194739902269609566000550215792232132403412681040940400765978021279617692667579601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5765018101815153865819495996770924849981471194739902269609566000550215792232132403412681040940400765978021279617692667579601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5765018101815153865819495996770924849981471194739902269609566000550215792232132403412681040940400765978021279617692667579601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32390959487421017841478549566073864639890884334773492017128257598587763872582841450193487021688403531747023752401 : Int) * 5765018101815153865819495996770924849981471194739902269609566000550215792232132403412681040940400765978021279617692667579601 = (32390959487421017841478549566073864639890884334773492017128257598587763872582841450193487021688403531747023752401 : Int) * 5765018101815153865819495996770924849981471194739902269609566000550215792232132403412681040940400765978021279617692667579601 := rfl
  have hBridge19 : (q11EdgeS000G021082P00LogP4 * (q11EdgeS000G021082P00LogY ^ 2)) = q11EdgeS000G021082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P00LogY ^ 2) 4 q11EdgeS000G021082P00LogP4 q11EdgeS000G021082P00LogP5 q11EdgeS000G021082P00LogP4_exact hBridge19
theorem q11EdgeS000G021082P00LogP6_exact : (q11EdgeS000G021082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G021082P00LogP6 := by
  have hBridge1 : q11EdgeS000G021082P00LogP6 = N3.frac (1029220849766670295154848701867562072716446050542240845575615106579097536730534859567957341023314466166327838951831363729654087440106081) (32580729963812015042744051070648897557928595922929496870396841944640654201347209725516336503612180453901452369741103675957962576967572427270689882721) := rfl
  have hBridge2 : q11EdgeS000G021082P00LogP5 = N3.frac (32390959487421017841478549566073864639890884334773492017128257598587763872582841450193487021688403531747023752401) (5765018101815153865819495996770924849981471194739902269609566000550215792232132403412681040940400765978021279617692667579601) := rfl
  have hBridge3 : q11EdgeS000G021082P00LogY = N3.frac (178255271209) (2377278526761) := rfl
  have hInt4 : (2377278526761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377278526761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5651453193798950593151121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178255271209 : Int) * (178255271209 : Int) * (5651453193798950593151121 : Int) = (31774941713794144321681 : Int) * 2377278526761 * 2377278526761 := rfl
  have hBridge8 : (q11EdgeS000G021082P00LogY * q11EdgeS000G021082P00LogY) = N3.frac (31774941713794144321681) (5651453193798950593151121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P00LogY ^ 2) = (q11EdgeS000G021082P00LogY * q11EdgeS000G021082P00LogY) := pow_two q11EdgeS000G021082P00LogY
  have hBridge10 : (q11EdgeS000G021082P00LogY ^ 2) = N3.frac (31774941713794144321681) (5651453193798950593151121) := hBridge9.trans hBridge8
  have hInt11 : (5765018101815153865819495996770924849981471194739902269609566000550215792232132403412681040940400765978021279617692667579601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5651453193798950593151121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32580729963812015042744051070648897557928595922929496870396841944640654201347209725516336503612180453901452369741103675957962576967572427270689882721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32390959487421017841478549566073864639890884334773492017128257598587763872582841450193487021688403531747023752401 : Int) * (31774941713794144321681 : Int) * (32580729963812015042744051070648897557928595922929496870396841944640654201347209725516336503612180453901452369741103675957962576967572427270689882721 : Int) = (1029220849766670295154848701867562072716446050542240845575615106579097536730534859567957341023314466166327838951831363729654087440106081 : Int) * 5765018101815153865819495996770924849981471194739902269609566000550215792232132403412681040940400765978021279617692667579601 * 5651453193798950593151121 := rfl
  have hBridge15 : (q11EdgeS000G021082P00LogP5 * (q11EdgeS000G021082P00LogY ^ 2)) = N3.frac (1029220849766670295154848701867562072716446050542240845575615106579097536730534859567957341023314466166327838951831363729654087440106081) (32580729963812015042744051070648897557928595922929496870396841944640654201347209725516336503612180453901452369741103675957962576967572427270689882721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32580729963812015042744051070648897557928595922929496870396841944640654201347209725516336503612180453901452369741103675957962576967572427270689882721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32580729963812015042744051070648897557928595922929496870396841944640654201347209725516336503612180453901452369741103675957962576967572427270689882721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1029220849766670295154848701867562072716446050542240845575615106579097536730534859567957341023314466166327838951831363729654087440106081 : Int) * 32580729963812015042744051070648897557928595922929496870396841944640654201347209725516336503612180453901452369741103675957962576967572427270689882721 = (1029220849766670295154848701867562072716446050542240845575615106579097536730534859567957341023314466166327838951831363729654087440106081 : Int) * 32580729963812015042744051070648897557928595922929496870396841944640654201347209725516336503612180453901452369741103675957962576967572427270689882721 := rfl
  have hBridge19 : (q11EdgeS000G021082P00LogP5 * (q11EdgeS000G021082P00LogY ^ 2)) = q11EdgeS000G021082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P00LogY ^ 2) 5 q11EdgeS000G021082P00LogP5 q11EdgeS000G021082P00LogP6 q11EdgeS000G021082P00LogP5_exact hBridge19
def q11EdgeS000G021082P00LogPositive : QI := ⟨((1689446014159 : Rat) / 1099511627776), ((1689446014161 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G021082P00LogPositive_exact : logPos q11EdgeS000G021082P00LogArgument q11EdgeS000G021082P00LogK = q11EdgeS000G021082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G021082P00LogArgument q11EdgeS000G021082P00LogK q11EdgeS000G021082P00LogDown q11EdgeS000G021082P00LogUp q11EdgeS000G021082P00LogY q11EdgeS000G021082P00LogH0 q11EdgeS000G021082P00LogP6 q11EdgeS000G021082P00LogPositive
    q11EdgeS000G021082P00LogDown_exact q11EdgeS000G021082P00LogUp_exact q11EdgeS000G021082P00LogY_exact q11EdgeS000G021082P00LogH0_exact q11EdgeS000G021082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082P00LogDown = N3.frac (1277766898985) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G021082P00LogUp = N3.frac (638883449493) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G021082P00LogY = N3.frac (178255271209) (2377278526761) := rfl
  have hBridge7 : q11EdgeS000G021082P00LogH0 = N3.frac (2223705784989727395632467632578821779752212942722963615663535372677970667958728952602445081068786143235757322595171394908584652) (2219531969198834238340505958756806067242866409974862373799682910211833080009370975313882200762054294901538192652811677018146385) := rfl
  have hBridge8 : q11EdgeS000G021082P00LogP6 = N3.frac (1029220849766670295154848701867562072716446050542240845575615106579097536730534859567957341023314466166327838951831363729654087440106081) (32580729963812015042744051070648897557928595922929496870396841944640654201347209725516336503612180453901452369741103675957962576967572427270689882721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1277766898985 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1277766898984 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G021082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2377278526761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2377278526760 rfl
  have hInt15 : (0 : Int) * 2377278526761 ≤ (178255271209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 178255271209 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G021082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2377278526761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2219531969198834238340505958756806067242866409974862373799682910211833080009370975313882200762054294901538192652811677018146385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5276445689835945887600763547104721754616907760291773859030241474517335586873922472268499577779116865695421348182450737906076799595837908985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (178255271209 : Int) * (2223705784989727395632467632578821779752212942722963615663535372677970667958728952602445081068786143235757322595171394908584652 : Int) * (5276445689835945887600763547104721754616907760291773859030241474517335586873922472268499577779116865695421348182450737906076799595837908985 : Int) = (396387277792366098187442759931252040419406782923001862262342738348476550036730115865069354282444465546911042365709980713268598904594884268 : Int) * 2377278526761 * 2219531969198834238340505958756806067242866409974862373799682910211833080009370975313882200762054294901538192652811677018146385 := rfl
  have hBridge21 : (q11EdgeS000G021082P00LogY * q11EdgeS000G021082P00LogH0) = N3.frac (396387277792366098187442759931252040419406782923001862262342738348476550036730115865069354282444465546911042365709980713268598904594884268) (5276445689835945887600763547104721754616907760291773859030241474517335586873922472268499577779116865695421348182450737906076799595837908985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (5276445689835945887600763547104721754616907760291773859030241474517335586873922472268499577779116865695421348182450737906076799595837908985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5276445689835945887600763547104721754616907760291773859030241474517335586873922472268499577779116865695421348182450737906076799595837908985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (396387277792366098187442759931252040419406782923001862262342738348476550036730115865069354282444465546911042365709980713268598904594884268 : Int) * (5276445689835945887600763547104721754616907760291773859030241474517335586873922472268499577779116865695421348182450737906076799595837908985 : Int) = (792774555584732196374885519862504080838813565846003724524685476696953100073460231730138708564888931093822084731419961426537197809189768536 : Int) * 1 * 5276445689835945887600763547104721754616907760291773859030241474517335586873922472268499577779116865695421348182450737906076799595837908985 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G021082P00LogY * q11EdgeS000G021082P00LogH0)) = N3.frac (792774555584732196374885519862504080838813565846003724524685476696953100073460231730138708564888931093822084731419961426537197809189768536) (5276445689835945887600763547104721754616907760291773859030241474517335586873922472268499577779116865695421348182450737906076799595837908985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2377278526761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (32580729963812015042744051070648897557928595922929496870396841944640654201347209725516336503612180453901452369741103675957962576967572427270689882721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (77453469729168995964365348172029155914801303170495105419327964571582304739325939797713567633345090104345724964216343201767506810340641650772630464551086749996681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (178255271209 : Int) * (1029220849766670295154848701867562072716446050542240845575615106579097536730534859567957341023314466166327838951831363729654087440106081 : Int) * (77453469729168995964365348172029155914801303170495105419327964571582304739325939797713567633345090104345724964216343201767506810340641650772630464551086749996681 : Int) = (183464041709115257831711634002763862071712270094024063438678758540254471620365330543914964390253421758571823435965574028861815112391510012385121929 : Int) * 2377278526761 * 32580729963812015042744051070648897557928595922929496870396841944640654201347209725516336503612180453901452369741103675957962576967572427270689882721 := rfl
  have hBridge31 : (q11EdgeS000G021082P00LogY * q11EdgeS000G021082P00LogP6) = N3.frac (183464041709115257831711634002763862071712270094024063438678758540254471620365330543914964390253421758571823435965574028861815112391510012385121929) (77453469729168995964365348172029155914801303170495105419327964571582304739325939797713567633345090104345724964216343201767506810340641650772630464551086749996681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2377278526761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2377278526761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5651453193798950593151121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (178255271209 : Int) * (178255271209 : Int) * (5651453193798950593151121 : Int) = (31774941713794144321681 : Int) * 2377278526761 * 2377278526761 := rfl
  have hBridge36 : (q11EdgeS000G021082P00LogY * q11EdgeS000G021082P00LogY) = N3.frac (31774941713794144321681) (5651453193798950593151121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G021082P00LogY ^ 2) = (q11EdgeS000G021082P00LogY * q11EdgeS000G021082P00LogY) := pow_two q11EdgeS000G021082P00LogY
  have hBridge38 : (q11EdgeS000G021082P00LogY ^ 2) = N3.frac (31774941713794144321681) (5651453193798950593151121) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5651453193798950593151121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5651453193798950593151121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5651453193798950593151121 - (31774941713794144321681 : Int) * 1) * (5651453193798950593151121 : Int) = (5619678252085156448829440 : Int) * 1 * 5651453193798950593151121 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G021082P00LogY ^ 2)) = N3.frac (5619678252085156448829440) (5651453193798950593151121) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (77453469729168995964365348172029155914801303170495105419327964571582304739325939797713567633345090104345724964216343201767506810340641650772630464551086749996681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5651453193798950593151121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (77017992445401366051393977485050902944682631784840921059360760267023792188901976844070643305607677121159786537688477830725015202966246973396793835817355014307840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5619678252085156448829440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (183464041709115257831711634002763862071712270094024063438678758540254471620365330543914964390253421758571823435965574028861815112391510012385121929 : Int) * 5651453193798950593151121 * (77017992445401366051393977485050902944682631784840921059360760267023792188901976844070643305607677121159786537688477830725015202966246973396793835817355014307840 : Int) = (183464041709115257831711634002763862071712270094024063438678758540254471620365330543914964390253421758571823435965574028861815112391510012385121929 : Int) * 77453469729168995964365348172029155914801303170495105419327964571582304739325939797713567633345090104345724964216343201767506810340641650772630464551086749996681 * (5619678252085156448829440 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G021082P00LogY * q11EdgeS000G021082P00LogP6) / ((1 : Rat) - (q11EdgeS000G021082P00LogY ^ 2))) = N3.frac (183464041709115257831711634002763862071712270094024063438678758540254471620365330543914964390253421758571823435965574028861815112391510012385121929) (77017992445401366051393977485050902944682631784840921059360760267023792188901976844070643305607677121159786537688477830725015202966246973396793835817355014307840) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (77017992445401366051393977485050902944682631784840921059360760267023792188901976844070643305607677121159786537688477830725015202966246973396793835817355014307840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (38508996222700683025696988742525451472341315892420460529680380133511896094450988422035321652803838560579893268844238915362507601483123486698396917908677507153920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (183464041709115257831711634002763862071712270094024063438678758540254471620365330543914964390253421758571823435965574028861815112391510012385121929 : Int) * (38508996222700683025696988742525451472341315892420460529680380133511896094450988422035321652803838560579893268844238915362507601483123486698396917908677507153920 : Int) = (183464041709115257831711634002763862071712270094024063438678758540254471620365330543914964390253421758571823435965574028861815112391510012385121929 : Int) * 1 * 77017992445401366051393977485050902944682631784840921059360760267023792188901976844070643305607677121159786537688477830725015202966246973396793835817355014307840 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G021082P00LogY * q11EdgeS000G021082P00LogP6) / ((1 : Rat) - (q11EdgeS000G021082P00LogY ^ 2)))) = N3.frac (183464041709115257831711634002763862071712270094024063438678758540254471620365330543914964390253421758571823435965574028861815112391510012385121929) (38508996222700683025696988742525451472341315892420460529680380133511896094450988422035321652803838560579893268844238915362507601483123486698396917908677507153920) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G021082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G021082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G021082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G021082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((638883449493 : Int) * 1099511627776 - (1277766898985 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G021082P00LogUp - q11EdgeS000G021082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1277766898985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1277766898985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1277766898985 : Int) = (1 : Int) * 1099511627776 * (1277766898985 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G021082P00LogUp - q11EdgeS000G021082P00LogDown) / q11EdgeS000G021082P00LogDown) = N3.frac (1) (1277766898985) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (5276445689835945887600763547104721754616907760291773859030241474517335586873922472268499577779116865695421348182450737906076799595837908985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (38508996222700683025696988742525451472341315892420460529680380133511896094450988422035321652803838560579893268844238915362507601483123486698396917908677507153920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (988397569715984197659556044391486587790093774572125153595129756760138666424242036165573255755298523054883927233668798827637695104733502825258854226322722683617280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((792774555584732196374885519862504080838813565846003724524685476696953100073460231730138708564888931093822084731419961426537197809189768536 : Int) * 38508996222700683025696988742525451472341315892420460529680380133511896094450988422035321652803838560579893268844238915362507601483123486698396917908677507153920 - (183464041709115257831711634002763862071712270094024063438678758540254471620365330543914964390253421758571823435965574028861815112391510012385121929 : Int) * 5276445689835945887600763547104721754616907760291773859030241474517335586873922472268499577779116865695421348182450737906076799595837908985) * (988397569715984197659556044391486587790093774572125153595129756760138666424242036165573255755298523054883927233668798827637695104733502825258854226322722683617280 : Int) = (148504597627528442192531822015707393187741924226601850066233564274529146042839416363798611462976000130527913843541201216316228019211115263198917780220424839953817 : Int) * 5276445689835945887600763547104721754616907760291773859030241474517335586873922472268499577779116865695421348182450737906076799595837908985 * 38508996222700683025696988742525451472341315892420460529680380133511896094450988422035321652803838560579893268844238915362507601483123486698396917908677507153920 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G021082P00LogY * q11EdgeS000G021082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G021082P00LogY * q11EdgeS000G021082P00LogP6) / ((1 : Rat) - (q11EdgeS000G021082P00LogY ^ 2))))) = N3.frac (148504597627528442192531822015707393187741924226601850066233564274529146042839416363798611462976000130527913843541201216316228019211115263198917780220424839953817) (988397569715984197659556044391486587790093774572125153595129756760138666424242036165573255755298523054883927233668798827637695104733502825258854226322722683617280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G021082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (988397569715984197659556044391486587790093774572125153595129756760138666424242036165573255755298523054883927233668798827637695104733502825258854226322722683617280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (94260937663649005666690449179791125086793305833065524444115615535749308245109752289349866462259151750076668475500945933116693029855108530546079084999344128000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((148504597627528442192531822015707393187741924226601850066233564274529146042839416363798611462976000130527913843541201216316228019211115263198917780220424839953817 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 988397569715984197659556044391486587790093774572125153595129756760138666424242036165573255755298523054883927233668798827637695104733502825258854226322722683617280) * (94260937663649005666690449179791125086793305833065524444115615535749308245109752289349866462259151750076668475500945933116693029855108530546079084999344128000000000000000000000 : Int) = (144835908419551973653827168197427756773384177927828745785690670143645135432369909708075023073601143325043190734917338996391158457334843788727259431444683500466429411019585122377 : Int) * 988397569715984197659556044391486587790093774572125153595129756760138666424242036165573255755298523054883927233668798827637695104733502825258854226322722683617280 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G021082P00LogY * q11EdgeS000G021082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G021082P00LogY * q11EdgeS000G021082P00LogP6) / ((1 : Rat) - (q11EdgeS000G021082P00LogY ^ 2))))) + ((q11EdgeS000G021082P00LogK : Rat) * L2.lo)) = N3.frac (144835908419551973653827168197427756773384177927828745785690670143645135432369909708075023073601143325043190734917338996391158457334843788727259431444683500466429411019585122377) (94260937663649005666690449179791125086793305833065524444115615535749308245109752289349866462259151750076668475500945933116693029855108530546079084999344128000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (5276445689835945887600763547104721754616907760291773859030241474517335586873922472268499577779116865695421348182450737906076799595837908985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (38508996222700683025696988742525451472341315892420460529680380133511896094450988422035321652803838560579893268844238915362507601483123486698396917908677507153920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2965192709147952592978668133174459763370281323716375460785389270280415999272726108496719767265895569164651781701006396482913085314200508475776562678968168050851840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((792774555584732196374885519862504080838813565846003724524685476696953100073460231730138708564888931093822084731419961426537197809189768536 : Int) * 38508996222700683025696988742525451472341315892420460529680380133511896094450988422035321652803838560579893268844238915362507601483123486698396917908677507153920 + (183464041709115257831711634002763862071712270094024063438678758540254471620365330543914964390253421758571823435965574028861815112391510012385121929 : Int) * 5276445689835945887600763547104721754616907760291773859030241474517335586873922472268499577779116865695421348182450737906076799595837908985) * (2965192709147952592978668133174459763370281323716375460785389270280415999272726108496719767265895569164651781701006396482913085314200508475776562678968168050851840 : Int) = (445513792882613580040018669796828263154862198314564593888295172529356994657333448280025370649831763296099840557574423709757822756033790509124061633203181828638517 : Int) * 5276445689835945887600763547104721754616907760291773859030241474517335586873922472268499577779116865695421348182450737906076799595837908985 * 38508996222700683025696988742525451472341315892420460529680380133511896094450988422035321652803838560579893268844238915362507601483123486698396917908677507153920 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G021082P00LogY * q11EdgeS000G021082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G021082P00LogY * q11EdgeS000G021082P00LogP6) / ((1 : Rat) - (q11EdgeS000G021082P00LogY ^ 2))))) = N3.frac (445513792882613580040018669796828263154862198314564593888295172529356994657333448280025370649831763296099840557574423709757822756033790509124061633203181828638517) (2965192709147952592978668133174459763370281323716375460785389270280415999272726108496719767265895569164651781701006396482913085314200508475776562678968168050851840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2965192709147952592978668133174459763370281323716375460785389270280415999272726108496719767265895569164651781701006396482913085314200508475776562678968168050851840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1277766898985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2965192709147952592978668133174459763370281323716375460785389270280415999272726108496719767265895569164651781701006396482913085314200508475776562678968168050851840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((445513792882613580040018669796828263154862198314564593888295172529356994657333448280025370649831763296099840557574423709757822756033790509124061633203181828638517 : Int) * 1277766898985 + (1 : Int) * 2965192709147952592978668133174459763370281323716375460785389270280415999272726108496719767265895569164651781701006396482913085314200508475776562678968168050851840) * (2965192709147952592978668133174459763370281323716375460785389270280415999272726108496719767265895569164651781701006396482913085314200508475776562678968168050851840 : Int) = (445513792884934185395739941829337290620021236821906351926219194406334925041516209110047050152539748972137074759166626870065929503982607648214336944492280023025461 : Int) * 2965192709147952592978668133174459763370281323716375460785389270280415999272726108496719767265895569164651781701006396482913085314200508475776562678968168050851840 * 1277766898985 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G021082P00LogY * q11EdgeS000G021082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G021082P00LogY * q11EdgeS000G021082P00LogP6) / ((1 : Rat) - (q11EdgeS000G021082P00LogY ^ 2))))) + ((q11EdgeS000G021082P00LogUp - q11EdgeS000G021082P00LogDown) / q11EdgeS000G021082P00LogDown)) = N3.frac (445513792884934185395739941829337290620021236821906351926219194406334925041516209110047050152539748972137074759166626870065929503982607648214336944492280023025461) (2965192709147952592978668133174459763370281323716375460785389270280415999272726108496719767265895569164651781701006396482913085314200508475776562678968168050851840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G021082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2965192709147952592978668133174459763370281323716375460785389270280415999272726108496719767265895569164651781701006396482913085314200508475776562678968168050851840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (282782812990947017000071347539373375260379917499196573332346846607247924735329256868049599386777455250230005426502837799350079089565325591638237254998032384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((445513792884934185395739941829337290620021236821906351926219194406334925041516209110047050152539748972137074759166626870065929503982607648214336944492280023025461 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 2965192709147952592978668133174459763370281323716375460785389270280415999272726108496719767265895569164651781701006396482913085314200508475776562678968168050851840) * (282782812990947017000071347539373375260379917499196573332346846607247924735329256868049599386777455250230005426502837799350079089565325591638237254998032384000000000000000000000 : Int) = (434507725258879925594819942740830539783000510507009350727419897873541401268820767576298361739624879330974715786435634996780606281900549838050618490415155401770416613391505338149 : Int) * 2965192709147952592978668133174459763370281323716375460785389270280415999272726108496719767265895569164651781701006396482913085314200508475776562678968168050851840 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G021082P00LogY * q11EdgeS000G021082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G021082P00LogY * q11EdgeS000G021082P00LogP6) / ((1 : Rat) - (q11EdgeS000G021082P00LogY ^ 2))))) + ((q11EdgeS000G021082P00LogUp - q11EdgeS000G021082P00LogDown) / q11EdgeS000G021082P00LogDown)) + ((q11EdgeS000G021082P00LogK : Rat) * L2.hi)) = N3.frac (434507725258879925594819942740830539783000510507009350727419897873541401268820767576298361739624879330974715786435634996780606281900549838050618490415155401770416613391505338149) (282782812990947017000071347539373375260379917499196573332346846607247924735329256868049599386777455250230005426502837799350079089565325591638237254998032384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (94260937663649005666690449179791125086793305833065524444115615535749308245109752289349866462259151750076668475500945933116693029855108530546079084999344128000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1689446014159 : Int) * 94260937663649005666690449179791125086793305833065524444115615535749308245109752289349866462259151750076668475500945933116693029855108530546079084999344128000000000000000000000 ≤ (144835908419551973653827168197427756773384177927828745785690670143645135432369909708075023073601143325043190734917338996391158457334843788727259431444683500466429411019585122377 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55479689579192197254865536022703555274959627801137969413020413206866975745756431081317624805558831857085073190286785522732844610759246933456530720171948600744989720927432343552 rfl
  have hInt114 : (144835908419551973653827168197427756773384177927828745785690670143645135432369909708075023073601143325043190734917338996391158457334843788727259431444683500466429411019585122377 : Int) * 1099511627776 < ((1689446014159 : Int)+1) * 94260937663649005666690449179791125086793305833065524444115615535749308245109752289349866462259151750076668475500945933116693029855108530546079084999344128000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38781248084456808411824913157087569811833678031927555031095202328882332499353321208032241656700319892991595285214160410383848419095861597089548364827395527255010279072567656447 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G021082P00LogY * q11EdgeS000G021082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G021082P00LogY * q11EdgeS000G021082P00LogP6) / ((1 : Rat) - (q11EdgeS000G021082P00LogY ^ 2))))) + ((q11EdgeS000G021082P00LogK : Rat) * L2.lo))) = N3.frac (1689446014159) 1099511627776 := root129_rdn_cert (1689446014159 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (282782812990947017000071347539373375260379917499196573332346846607247924735329256868049599386777455250230005426502837799350079089565325591638237254998032384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1689446014161 : Int)-1) * 282782812990947017000071347539373375260379917499196573332346846607247924735329256868049599386777455250230005426502837799350079089565325591638237254998032384000000000000000000000 < (434507725258879925594819942740830539783000510507009350727419897873541401268820767576298361739624879330974715786435634996780606281900549838050618490415155401770416613391505338149 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129951954777941740583229197304813334673556457294812588329261699775427962848373255801078173378739520002418868321459976213743711648584963975086020029187485391767314319200300826623 rfl
  have hInt118 : (434507725258879925594819942740830539783000510507009350727419897873541401268820767576298361739624879330974715786435634996780606281900549838050618490415155401770416613391505338149 : Int) * 1099511627776 ≤ (1689446014161 : Int) * 282782812990947017000071347539373375260379917499196573332346846607247924735329256868049599386777455250230005426502837799350079089565325591638237254998032384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 152830858213005276416842150234560040586823460204383985003085146831819961886956001066971426008037935247811137105042861585606367440980361616552217225810546992232685680799699173376 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G021082P00LogY * q11EdgeS000G021082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G021082P00LogY * q11EdgeS000G021082P00LogP6) / ((1 : Rat) - (q11EdgeS000G021082P00LogY ^ 2))))) + ((q11EdgeS000G021082P00LogUp - q11EdgeS000G021082P00LogDown) / q11EdgeS000G021082P00LogDown)) + ((q11EdgeS000G021082P00LogK : Rat) * L2.hi))) = N3.frac (1689446014161) 1099511627776 := root129_rup_cert (1689446014161 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G021082P00LogPositive.lo = N3.frac (1689446014159) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G021082P00LogPositive.hi = N3.frac (1689446014161) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1689446014159 : Int) * 1099511627776 = (1689446014159 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G021082P00LogY * q11EdgeS000G021082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G021082P00LogY * q11EdgeS000G021082P00LogP6) / ((1 : Rat) - (q11EdgeS000G021082P00LogY ^ 2))))) + ((q11EdgeS000G021082P00LogK : Rat) * L2.lo))) = q11EdgeS000G021082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1689446014161 : Int) * 1099511627776 = (1689446014161 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G021082P00LogY * q11EdgeS000G021082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G021082P00LogY * q11EdgeS000G021082P00LogP6) / ((1 : Rat) - (q11EdgeS000G021082P00LogY ^ 2))))) + ((q11EdgeS000G021082P00LogUp - q11EdgeS000G021082P00LogDown) / q11EdgeS000G021082P00LogDown)) + ((q11EdgeS000G021082P00LogK : Rat) * L2.hi))) = q11EdgeS000G021082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G021082P00LogValue : QI := ⟨((1689446014159 : Rat) / 1099511627776), ((1689446014161 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G021082P00LogValue_exact : logI q11EdgeS000G021082P00LogArgument = q11EdgeS000G021082P00LogValue := by
  refine q11LogI082_exact q11EdgeS000G021082P00LogArgument q11EdgeS000G021082P00LogK q11EdgeS000G021082P00LogPositive q11EdgeS000G021082P00LogValue q11EdgeS000G021082P00LogK_exact q11EdgeS000G021082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082P00LogArgument = N3.frac (454200959586132260141761106283264444330481) (97709378136278240986551522360162025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97709378136278240986551522360162025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97709378136278240986551522360162024999999 rfl
  have hInt7 : (0 : Int) * 97709378136278240986551522360162025000000 < (454200959586132260141761106283264444330481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 454200959586132260141761106283264444330480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G021082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G021082P00LogPositive.lo = N3.frac (1689446014159) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G021082P00LogPositive.hi = N3.frac (1689446014161) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G021082P00LogValue.lo = N3.frac (1689446014159) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G021082P00LogValue.hi = N3.frac (1689446014161) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1689446014159 : Int) * 1099511627776 = (1689446014159 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G021082P00LogPositive.lo = q11EdgeS000G021082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1689446014161 : Int) * 1099511627776 = (1689446014161 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G021082P00LogPositive.hi = q11EdgeS000G021082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G021082P00AtanMagnitude : Rat := ((673840985617378417191 : Rat) / 11801935787500000000)
def q11EdgeS000G021082P00AtanReduced : Rat := ((11801935787500000000 : Rat) / 673840985617378417191)
def q11EdgeS000G021082P00AtanRatio : Rat := ((11801935787500000000 : Rat) / 673840985617378417191)
def q11EdgeS000G021082P00AtanDown : Rat := ((9628655651 : Rat) / 549755813888)
def q11EdgeS000G021082P00AtanUp : Rat := ((19257311303 : Rat) / 1099511627776)
def q11EdgeS000G021082P00AtanIndex : Nat := 0
theorem q11EdgeS000G021082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G021082P00AtanArgument = q11EdgeS000G021082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G021082P00AtanArgument = N3.frac (673840985617378417191) (11801935787500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11801935787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11801935787499999999 rfl
  have hInt5 : (0 : Int) * 11801935787500000000 ≤ (673840985617378417191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 673840985617378417191 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G021082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G021082P00AtanMagnitude = N3.frac (673840985617378417191) (11801935787500000000) := rfl
  have hInt8 : (11801935787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11801935787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (673840985617378417191 : Int) * 11801935787500000000 = (673840985617378417191 : Int) * 11801935787500000000 := rfl
  have hBridge11 : q11EdgeS000G021082P00AtanArgument = q11EdgeS000G021082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G021082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G021082P00AtanMagnitude = q11EdgeS000G021082P00AtanReduced := by
  have hBridge1 : q11EdgeS000G021082P00AtanMagnitude = N3.frac (673840985617378417191) (11801935787500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11801935787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11801935787499999999 rfl
  have hInt5 : (1 : Int) * 11801935787500000000 < (673840985617378417191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 662039049829878417190 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G021082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (11801935787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (673840985617378417191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (673840985617378417191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 11801935787500000000 * (673840985617378417191 : Int) = (11801935787500000000 : Int) * 1 * (673840985617378417191 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G021082P00AtanMagnitude) = N3.frac (11801935787500000000) (673840985617378417191) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G021082P00AtanReduced = N3.frac (11801935787500000000) (673840985617378417191) := rfl
  have hInt14 : (673840985617378417191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (673840985617378417191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11801935787500000000 : Int) * 673840985617378417191 = (11801935787500000000 : Int) * 673840985617378417191 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G021082P00AtanMagnitude) = q11EdgeS000G021082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G021082P00AtanIndex_exact : atIdx q11EdgeS000G021082P00AtanReduced = q11EdgeS000G021082P00AtanIndex := by
  have hBridge1 : q11EdgeS000G021082P00AtanReduced = N3.frac (11801935787500000000) (673840985617378417191) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (673840985617378417191 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 673840985617378417190 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (11801935787500000000 : Int) * 8 < (1 : Int) * 673840985617378417191 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 579425499317378417190 rfl
  have hBridge13 : q11EdgeS000G021082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G021082P00AtanIndex]
theorem q11EdgeS000G021082P00AtanRatio_exact : (q11EdgeS000G021082P00AtanReduced - (q11EdgeS000G021082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G021082P00AtanReduced * ((q11EdgeS000G021082P00AtanIndex : Rat) / 4)) = q11EdgeS000G021082P00AtanRatio := by
  have hBridge1 : q11EdgeS000G021082P00AtanReduced = N3.frac (11801935787500000000) (673840985617378417191) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G021082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G021082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G021082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G021082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (673840985617378417191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (673840985617378417191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((11801935787500000000 : Int) * 1 - (0 : Int) * 673840985617378417191) * (673840985617378417191 : Int) = (11801935787500000000 : Int) * 673840985617378417191 * 1 := rfl
  have hBridge16 : (q11EdgeS000G021082P00AtanReduced - ((q11EdgeS000G021082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (11801935787500000000) (673840985617378417191) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (673840985617378417191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11801935787500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 673840985617378417191 * 1 := rfl
  have hBridge22 : (q11EdgeS000G021082P00AtanReduced * ((q11EdgeS000G021082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G021082P00AtanReduced * ((q11EdgeS000G021082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (673840985617378417191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (673840985617378417191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (11801935787500000000 : Int) * 1 * (673840985617378417191 : Int) = (11801935787500000000 : Int) * 673840985617378417191 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G021082P00AtanReduced - ((q11EdgeS000G021082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G021082P00AtanReduced * ((q11EdgeS000G021082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (11801935787500000000) (673840985617378417191) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G021082P00AtanRatio = N3.frac (11801935787500000000) (673840985617378417191) := rfl
  have hInt35 : (673840985617378417191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (673840985617378417191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (11801935787500000000 : Int) * 673840985617378417191 = (11801935787500000000 : Int) * 673840985617378417191 := rfl
  have hBridge38 : ((q11EdgeS000G021082P00AtanReduced - ((q11EdgeS000G021082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G021082P00AtanReduced * ((q11EdgeS000G021082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G021082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G021082P00AtanDown_exact : rdn q11EdgeS000G021082P00AtanRatio = q11EdgeS000G021082P00AtanDown := by
  have hBridge1 : q11EdgeS000G021082P00AtanRatio = N3.frac (11801935787500000000) (673840985617378417191) := rfl
  have hInt2 : 0 < (673840985617378417191 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (19257311302 : Int) * 673840985617378417191 ≤ (11801935787500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 541592592616884607318 rfl
  have hInt4 : (11801935787500000000 : Int) * 1099511627776 < ((19257311302 : Int)+1) * 673840985617378417191 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132248393000493809872 rfl
  have hBridge5 : (rdn q11EdgeS000G021082P00AtanRatio) = N3.frac (19257311302) 1099511627776 := root129_rdn_cert (19257311302 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G021082P00AtanDown = N3.frac (9628655651) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19257311302 : Int) * 549755813888 = (9628655651 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G021082P00AtanRatio) = q11EdgeS000G021082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G021082P00AtanUp_exact : rup q11EdgeS000G021082P00AtanRatio = q11EdgeS000G021082P00AtanUp := by
  have hBridge1 : q11EdgeS000G021082P00AtanRatio = N3.frac (11801935787500000000) (673840985617378417191) := rfl
  have hInt2 : 0 < (673840985617378417191 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((19257311303 : Int)-1) * 673840985617378417191 < (11801935787500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 541592592616884607317 rfl
  have hInt4 : (11801935787500000000 : Int) * 1099511627776 ≤ (19257311303 : Int) * 673840985617378417191 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 132248393000493809873 rfl
  have hBridge5 : (rup q11EdgeS000G021082P00AtanRatio) = N3.frac (19257311303) 1099511627776 := root129_rup_cert (19257311303 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G021082P00AtanUp = N3.frac (19257311303) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19257311303 : Int) * 1099511627776 = (19257311303 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G021082P00AtanRatio) = q11EdgeS000G021082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G021082P00AtanH0 : Rat := ((8736895605044728655881013488574051783525742741153863730146872420474851875015164247775351679279480316533526229776566766797 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS000G021082P00AtanH1 : Rat := ((9635199434526736188357079830677575122173464786569806186979703982796395616672860092404082919399963 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS000G021082P00AtanH2 : Rat := ((19127449925714040241129296410724542284236393692763452363922627842173856317 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G021082P00AtanH3 : Rat := ((9040884368374366029684605099841810769252173680239 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G021082P00AtanH4 : Rat := ((3323711604853420422337775 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G021082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G021082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G021082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G021082P00AtanP1 : Rat := ((92711009645534233801 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G021082P00AtanP2 : Rat := ((8595331309494341736179677427044130907601 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G021082P00AtanP3 : Rat := ((796881843941092313292205588965389412706042601061154262021401 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G021082P00AtanP4 : Rat := ((73879720319973715485905572628515101228037224780156666855531792382259687999575201 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G021082P00AtanP5 : Rat := ((6849463463194454666363633899765639447973123674527091839818054310665536928344024653902900791015569001 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G021082P00AtanP6 : Rat := ((635020673202955403984507116676954793087072995261345275981658123392308502835617828199044715055814803171384168722582002801 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G021082P00AtanH6_exact : hsum (-q11EdgeS000G021082P00AtanDown ^ 2) 6 0 = q11EdgeS000G021082P00AtanH6 := by
  have hBridge1 : q11EdgeS000G021082P00AtanDown = N3.frac (9628655651) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9628655651 : Int) * (9628655651 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (92711009645534233801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G021082P00AtanDown * q11EdgeS000G021082P00AtanDown) = N3.frac (92711009645534233801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P00AtanDown ^ 2) = (q11EdgeS000G021082P00AtanDown * q11EdgeS000G021082P00AtanDown) := pow_two q11EdgeS000G021082P00AtanDown
  have hBridge8 : (q11EdgeS000G021082P00AtanDown ^ 2) = N3.frac (92711009645534233801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082P00AtanDown ^ 2)) = N3.frac (-92711009645534233801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (92711009645534233801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G021082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G021082P00AtanH5_exact : hsum (-q11EdgeS000G021082P00AtanDown ^ 2) 5 1 = q11EdgeS000G021082P00AtanH5 := by
  have hBridge1 : q11EdgeS000G021082P00AtanDown = N3.frac (9628655651) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9628655651 : Int) * (9628655651 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (92711009645534233801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G021082P00AtanDown * q11EdgeS000G021082P00AtanDown) = N3.frac (92711009645534233801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P00AtanDown ^ 2) = (q11EdgeS000G021082P00AtanDown * q11EdgeS000G021082P00AtanDown) := pow_two q11EdgeS000G021082P00AtanDown
  have hBridge8 : (q11EdgeS000G021082P00AtanDown ^ 2) = N3.frac (92711009645534233801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082P00AtanDown ^ 2)) = N3.frac (-92711009645534233801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (92711009645534233801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-92711009645534233801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G021082P00AtanDown ^ 2)) * q11EdgeS000G021082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G021082P00AtanDown ^ 2)) * q11EdgeS000G021082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G021082P00AtanDown ^ 2)) * q11EdgeS000G021082P00AtanH6)) = q11EdgeS000G021082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082P00AtanDown ^ 2) 5 0 q11EdgeS000G021082P00AtanH6 q11EdgeS000G021082P00AtanH5 q11EdgeS000G021082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_78fb854e953a012f : q11EdgeS000G021082P00AtanH4 = N3.frac (3323711604853420422337775) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G021082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P00AtanH4_exact : hsum (-q11EdgeS000G021082P00AtanDown ^ 2) 4 2 = q11EdgeS000G021082P00AtanH4 := by
  have hBridge1 : q11EdgeS000G021082P00AtanDown = N3.frac (9628655651) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9628655651 : Int) * (9628655651 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (92711009645534233801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G021082P00AtanDown * q11EdgeS000G021082P00AtanDown) = N3.frac (92711009645534233801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P00AtanDown ^ 2) = (q11EdgeS000G021082P00AtanDown * q11EdgeS000G021082P00AtanDown) := pow_two q11EdgeS000G021082P00AtanDown
  have hBridge8 : (q11EdgeS000G021082P00AtanDown ^ 2) = N3.frac (92711009645534233801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082P00AtanDown ^ 2)) = N3.frac (-92711009645534233801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (92711009645534233801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082P00AtanH4 = N3.frac (3323711604853420422337775) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_78fb854e953a012f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-92711009645534233801 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-92711009645534233801 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G021082P00AtanDown ^ 2)) * q11EdgeS000G021082P00AtanH5) = N3.frac (-92711009645534233801) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-92711009645534233801 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323711604853420422337775 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G021082P00AtanDown ^ 2)) * q11EdgeS000G021082P00AtanH5)) = N3.frac (3323711604853420422337775) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323711604853420422337775 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323711604853420422337775 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G021082P00AtanDown ^ 2)) * q11EdgeS000G021082P00AtanH5)) = q11EdgeS000G021082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082P00AtanDown ^ 2) 4 1 q11EdgeS000G021082P00AtanH5 q11EdgeS000G021082P00AtanH4 q11EdgeS000G021082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_19612ecb8d9559ae : q11EdgeS000G021082P00AtanH3 = N3.frac (9040884368374366029684605099841810769252173680239) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G021082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P00AtanH3_exact : hsum (-q11EdgeS000G021082P00AtanDown ^ 2) 3 3 = q11EdgeS000G021082P00AtanH3 := by
  have hBridge1 : q11EdgeS000G021082P00AtanDown = N3.frac (9628655651) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9628655651 : Int) * (9628655651 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (92711009645534233801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G021082P00AtanDown * q11EdgeS000G021082P00AtanDown) = N3.frac (92711009645534233801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P00AtanDown ^ 2) = (q11EdgeS000G021082P00AtanDown * q11EdgeS000G021082P00AtanDown) := pow_two q11EdgeS000G021082P00AtanDown
  have hBridge8 : (q11EdgeS000G021082P00AtanDown ^ 2) = N3.frac (92711009645534233801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082P00AtanDown ^ 2)) = N3.frac (-92711009645534233801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (92711009645534233801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082P00AtanH3 = N3.frac (9040884368374366029684605099841810769252173680239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_19612ecb8d9559ae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082P00AtanH4 = N3.frac (3323711604853420422337775) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_78fb854e953a012f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-92711009645534233801 : Int) * (3323711604853420422337775 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-308144658656539528670686084312916409844132775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G021082P00AtanDown ^ 2)) * q11EdgeS000G021082P00AtanH4) = N3.frac (-308144658656539528670686084312916409844132775) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-308144658656539528670686084312916409844132775 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9040884368374366029684605099841810769252173680239 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G021082P00AtanDown ^ 2)) * q11EdgeS000G021082P00AtanH4)) = N3.frac (9040884368374366029684605099841810769252173680239) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9040884368374366029684605099841810769252173680239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9040884368374366029684605099841810769252173680239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G021082P00AtanDown ^ 2)) * q11EdgeS000G021082P00AtanH4)) = q11EdgeS000G021082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082P00AtanDown ^ 2) 3 2 q11EdgeS000G021082P00AtanH4 q11EdgeS000G021082P00AtanH3 q11EdgeS000G021082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e9d4247a2ace5d33 : q11EdgeS000G021082P00AtanH2 = N3.frac (19127449925714040241129296410724542284236393692763452363922627842173856317) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G021082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P00AtanH2_exact : hsum (-q11EdgeS000G021082P00AtanDown ^ 2) 2 4 = q11EdgeS000G021082P00AtanH2 := by
  have hBridge1 : q11EdgeS000G021082P00AtanDown = N3.frac (9628655651) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9628655651 : Int) * (9628655651 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (92711009645534233801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G021082P00AtanDown * q11EdgeS000G021082P00AtanDown) = N3.frac (92711009645534233801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P00AtanDown ^ 2) = (q11EdgeS000G021082P00AtanDown * q11EdgeS000G021082P00AtanDown) := pow_two q11EdgeS000G021082P00AtanDown
  have hBridge8 : (q11EdgeS000G021082P00AtanDown ^ 2) = N3.frac (92711009645534233801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082P00AtanDown ^ 2)) = N3.frac (-92711009645534233801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (92711009645534233801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082P00AtanH2 = N3.frac (19127449925714040241129296410724542284236393692763452363922627842173856317) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e9d4247a2ace5d33
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082P00AtanH3 = N3.frac (9040884368374366029684605099841810769252173680239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_19612ecb8d9559ae
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-92711009645534233801 : Int) * (9040884368374366029684605099841810769252173680239 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-838189517880515527969367901474453991616075618571833397577861239558439 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G021082P00AtanDown ^ 2)) * q11EdgeS000G021082P00AtanH3) = N3.frac (-838189517880515527969367901474453991616075618571833397577861239558439) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-838189517880515527969367901474453991616075618571833397577861239558439 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19127449925714040241129296410724542284236393692763452363922627842173856317 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G021082P00AtanDown ^ 2)) * q11EdgeS000G021082P00AtanH3)) = N3.frac (19127449925714040241129296410724542284236393692763452363922627842173856317) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19127449925714040241129296410724542284236393692763452363922627842173856317 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19127449925714040241129296410724542284236393692763452363922627842173856317 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G021082P00AtanDown ^ 2)) * q11EdgeS000G021082P00AtanH3)) = q11EdgeS000G021082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082P00AtanDown ^ 2) 2 3 q11EdgeS000G021082P00AtanH3 q11EdgeS000G021082P00AtanH2 q11EdgeS000G021082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_551d85ccfd658eec : q11EdgeS000G021082P00AtanH1 = N3.frac (9635199434526736188357079830677575122173464786569806186979703982796395616672860092404082919399963) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G021082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P00AtanH1_exact : hsum (-q11EdgeS000G021082P00AtanDown ^ 2) 1 5 = q11EdgeS000G021082P00AtanH1 := by
  have hBridge1 : q11EdgeS000G021082P00AtanDown = N3.frac (9628655651) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9628655651 : Int) * (9628655651 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (92711009645534233801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G021082P00AtanDown * q11EdgeS000G021082P00AtanDown) = N3.frac (92711009645534233801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P00AtanDown ^ 2) = (q11EdgeS000G021082P00AtanDown * q11EdgeS000G021082P00AtanDown) := pow_two q11EdgeS000G021082P00AtanDown
  have hBridge8 : (q11EdgeS000G021082P00AtanDown ^ 2) = N3.frac (92711009645534233801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082P00AtanDown ^ 2)) = N3.frac (-92711009645534233801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (92711009645534233801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082P00AtanH1 = N3.frac (9635199434526736188357079830677575122173464786569806186979703982796395616672860092404082919399963) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_551d85ccfd658eec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082P00AtanH2 = N3.frac (19127449925714040241129296410724542284236393692763452363922627842173856317) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e9d4247a2ace5d33
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-92711009645534233801 : Int) * (19127449925714040241129296410724542284236393692763452363922627842173856317 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-1773325194557347448584507704583832381706007656498302429800146245259786751514264144828058770917 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G021082P00AtanDown ^ 2)) * q11EdgeS000G021082P00AtanH2) = N3.frac (-1773325194557347448584507704583832381706007656498302429800146245259786751514264144828058770917) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-1773325194557347448584507704583832381706007656498302429800146245259786751514264144828058770917 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9635199434526736188357079830677575122173464786569806186979703982796395616672860092404082919399963 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G021082P00AtanDown ^ 2)) * q11EdgeS000G021082P00AtanH2)) = N3.frac (9635199434526736188357079830677575122173464786569806186979703982796395616672860092404082919399963) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9635199434526736188357079830677575122173464786569806186979703982796395616672860092404082919399963 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9635199434526736188357079830677575122173464786569806186979703982796395616672860092404082919399963 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G021082P00AtanDown ^ 2)) * q11EdgeS000G021082P00AtanH2)) = q11EdgeS000G021082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082P00AtanDown ^ 2) 1 4 q11EdgeS000G021082P00AtanH2 q11EdgeS000G021082P00AtanH1 q11EdgeS000G021082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_31dd96dade94e8be : q11EdgeS000G021082P00AtanH0 = N3.frac (8736895605044728655881013488574051783525742741153863730146872420474851875015164247775351679279480316533526229776566766797) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G021082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P00AtanH0_exact : hsum (-q11EdgeS000G021082P00AtanDown ^ 2) 0 6 = q11EdgeS000G021082P00AtanH0 := by
  have hBridge1 : q11EdgeS000G021082P00AtanDown = N3.frac (9628655651) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9628655651 : Int) * (9628655651 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (92711009645534233801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G021082P00AtanDown * q11EdgeS000G021082P00AtanDown) = N3.frac (92711009645534233801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P00AtanDown ^ 2) = (q11EdgeS000G021082P00AtanDown * q11EdgeS000G021082P00AtanDown) := pow_two q11EdgeS000G021082P00AtanDown
  have hBridge8 : (q11EdgeS000G021082P00AtanDown ^ 2) = N3.frac (92711009645534233801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082P00AtanDown ^ 2)) = N3.frac (-92711009645534233801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (92711009645534233801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082P00AtanH0 = N3.frac (8736895605044728655881013488574051783525742741153863730146872420474851875015164247775351679279480316533526229776566766797) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_31dd96dade94e8be
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082P00AtanH1 = N3.frac (9635199434526736188357079830677575122173464786569806186979703982796395616672860092404082919399963) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_551d85ccfd658eec
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-92711009645534233801 : Int) * (9635199434526736188357079830677575122173464786569806186979703982796395616672860092404082919399963 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-893289067711054233986444033796013888740239464553722937341124850679385032057177411876005403798575971751593353872749363 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G021082P00AtanDown ^ 2)) * q11EdgeS000G021082P00AtanH1) = N3.frac (-893289067711054233986444033796013888740239464553722937341124850679385032057177411876005403798575971751593353872749363) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-893289067711054233986444033796013888740239464553722937341124850679385032057177411876005403798575971751593353872749363 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8736895605044728655881013488574051783525742741153863730146872420474851875015164247775351679279480316533526229776566766797 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G021082P00AtanDown ^ 2)) * q11EdgeS000G021082P00AtanH1)) = N3.frac (8736895605044728655881013488574051783525742741153863730146872420474851875015164247775351679279480316533526229776566766797) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8736895605044728655881013488574051783525742741153863730146872420474851875015164247775351679279480316533526229776566766797 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8736895605044728655881013488574051783525742741153863730146872420474851875015164247775351679279480316533526229776566766797 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G021082P00AtanDown ^ 2)) * q11EdgeS000G021082P00AtanH1)) = q11EdgeS000G021082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082P00AtanDown ^ 2) 0 5 q11EdgeS000G021082P00AtanH1 q11EdgeS000G021082P00AtanH0 q11EdgeS000G021082P00AtanH1_exact hBridge33
theorem q11EdgeS000G021082P00AtanP0_exact : (q11EdgeS000G021082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G021082P00AtanP0 := by
  have hBridge1 : q11EdgeS000G021082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G021082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f882393978dbc57e : q11EdgeS000G021082P00AtanP1 = N3.frac (92711009645534233801) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G021082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P00AtanP1_exact : (q11EdgeS000G021082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G021082P00AtanP1 := by
  have hBridge1 : q11EdgeS000G021082P00AtanP1 = N3.frac (92711009645534233801) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f882393978dbc57e
  have hBridge2 : q11EdgeS000G021082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G021082P00AtanDown = N3.frac (9628655651) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9628655651 : Int) * (9628655651 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (92711009645534233801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G021082P00AtanDown * q11EdgeS000G021082P00AtanDown) = N3.frac (92711009645534233801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P00AtanDown ^ 2) = (q11EdgeS000G021082P00AtanDown * q11EdgeS000G021082P00AtanDown) := pow_two q11EdgeS000G021082P00AtanDown
  have hBridge10 : (q11EdgeS000G021082P00AtanDown ^ 2) = N3.frac (92711009645534233801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (92711009645534233801 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (92711009645534233801 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082P00AtanP0 * (q11EdgeS000G021082P00AtanDown ^ 2)) = N3.frac (92711009645534233801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (92711009645534233801 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (92711009645534233801 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082P00AtanP0 * (q11EdgeS000G021082P00AtanDown ^ 2)) = q11EdgeS000G021082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P00AtanDown ^ 2) 0 q11EdgeS000G021082P00AtanP0 q11EdgeS000G021082P00AtanP1 q11EdgeS000G021082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c19d69eb900c67c1 : q11EdgeS000G021082P00AtanP2 = N3.frac (8595331309494341736179677427044130907601) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G021082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P00AtanP2_exact : (q11EdgeS000G021082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G021082P00AtanP2 := by
  have hBridge1 : q11EdgeS000G021082P00AtanP2 = N3.frac (8595331309494341736179677427044130907601) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c19d69eb900c67c1
  have hBridge2 : q11EdgeS000G021082P00AtanP1 = N3.frac (92711009645534233801) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f882393978dbc57e
  have hBridge3 : q11EdgeS000G021082P00AtanDown = N3.frac (9628655651) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9628655651 : Int) * (9628655651 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (92711009645534233801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G021082P00AtanDown * q11EdgeS000G021082P00AtanDown) = N3.frac (92711009645534233801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P00AtanDown ^ 2) = (q11EdgeS000G021082P00AtanDown * q11EdgeS000G021082P00AtanDown) := pow_two q11EdgeS000G021082P00AtanDown
  have hBridge10 : (q11EdgeS000G021082P00AtanDown ^ 2) = N3.frac (92711009645534233801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (92711009645534233801 : Int) * (92711009645534233801 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (8595331309494341736179677427044130907601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082P00AtanP1 * (q11EdgeS000G021082P00AtanDown ^ 2)) = N3.frac (8595331309494341736179677427044130907601) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8595331309494341736179677427044130907601 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (8595331309494341736179677427044130907601 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082P00AtanP1 * (q11EdgeS000G021082P00AtanDown ^ 2)) = q11EdgeS000G021082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P00AtanDown ^ 2) 1 q11EdgeS000G021082P00AtanP1 q11EdgeS000G021082P00AtanP2 q11EdgeS000G021082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5a7a9a1bb52d826e : q11EdgeS000G021082P00AtanP3 = N3.frac (796881843941092313292205588965389412706042601061154262021401) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G021082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P00AtanP3_exact : (q11EdgeS000G021082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G021082P00AtanP3 := by
  have hBridge1 : q11EdgeS000G021082P00AtanP3 = N3.frac (796881843941092313292205588965389412706042601061154262021401) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5a7a9a1bb52d826e
  have hBridge2 : q11EdgeS000G021082P00AtanP2 = N3.frac (8595331309494341736179677427044130907601) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c19d69eb900c67c1
  have hBridge3 : q11EdgeS000G021082P00AtanDown = N3.frac (9628655651) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9628655651 : Int) * (9628655651 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (92711009645534233801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G021082P00AtanDown * q11EdgeS000G021082P00AtanDown) = N3.frac (92711009645534233801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P00AtanDown ^ 2) = (q11EdgeS000G021082P00AtanDown * q11EdgeS000G021082P00AtanDown) := pow_two q11EdgeS000G021082P00AtanDown
  have hBridge10 : (q11EdgeS000G021082P00AtanDown ^ 2) = N3.frac (92711009645534233801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8595331309494341736179677427044130907601 : Int) * (92711009645534233801 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (796881843941092313292205588965389412706042601061154262021401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082P00AtanP2 * (q11EdgeS000G021082P00AtanDown ^ 2)) = N3.frac (796881843941092313292205588965389412706042601061154262021401) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (796881843941092313292205588965389412706042601061154262021401 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (796881843941092313292205588965389412706042601061154262021401 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082P00AtanP2 * (q11EdgeS000G021082P00AtanDown ^ 2)) = q11EdgeS000G021082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P00AtanDown ^ 2) 2 q11EdgeS000G021082P00AtanP2 q11EdgeS000G021082P00AtanP3 q11EdgeS000G021082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_231460aa8eee632b : q11EdgeS000G021082P00AtanP4 = N3.frac (73879720319973715485905572628515101228037224780156666855531792382259687999575201) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G021082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P00AtanP4_exact : (q11EdgeS000G021082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G021082P00AtanP4 := by
  have hBridge1 : q11EdgeS000G021082P00AtanP4 = N3.frac (73879720319973715485905572628515101228037224780156666855531792382259687999575201) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_231460aa8eee632b
  have hBridge2 : q11EdgeS000G021082P00AtanP3 = N3.frac (796881843941092313292205588965389412706042601061154262021401) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5a7a9a1bb52d826e
  have hBridge3 : q11EdgeS000G021082P00AtanDown = N3.frac (9628655651) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9628655651 : Int) * (9628655651 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (92711009645534233801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G021082P00AtanDown * q11EdgeS000G021082P00AtanDown) = N3.frac (92711009645534233801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P00AtanDown ^ 2) = (q11EdgeS000G021082P00AtanDown * q11EdgeS000G021082P00AtanDown) := pow_two q11EdgeS000G021082P00AtanDown
  have hBridge10 : (q11EdgeS000G021082P00AtanDown ^ 2) = N3.frac (92711009645534233801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (796881843941092313292205588965389412706042601061154262021401 : Int) * (92711009645534233801 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (73879720319973715485905572628515101228037224780156666855531792382259687999575201 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082P00AtanP3 * (q11EdgeS000G021082P00AtanDown ^ 2)) = N3.frac (73879720319973715485905572628515101228037224780156666855531792382259687999575201) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (73879720319973715485905572628515101228037224780156666855531792382259687999575201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (73879720319973715485905572628515101228037224780156666855531792382259687999575201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082P00AtanP3 * (q11EdgeS000G021082P00AtanDown ^ 2)) = q11EdgeS000G021082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P00AtanDown ^ 2) 3 q11EdgeS000G021082P00AtanP3 q11EdgeS000G021082P00AtanP4 q11EdgeS000G021082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_015a99d7a1efb6aa : q11EdgeS000G021082P00AtanP5 = N3.frac (6849463463194454666363633899765639447973123674527091839818054310665536928344024653902900791015569001) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G021082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P00AtanP5_exact : (q11EdgeS000G021082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G021082P00AtanP5 := by
  have hBridge1 : q11EdgeS000G021082P00AtanP5 = N3.frac (6849463463194454666363633899765639447973123674527091839818054310665536928344024653902900791015569001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_015a99d7a1efb6aa
  have hBridge2 : q11EdgeS000G021082P00AtanP4 = N3.frac (73879720319973715485905572628515101228037224780156666855531792382259687999575201) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_231460aa8eee632b
  have hBridge3 : q11EdgeS000G021082P00AtanDown = N3.frac (9628655651) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9628655651 : Int) * (9628655651 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (92711009645534233801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G021082P00AtanDown * q11EdgeS000G021082P00AtanDown) = N3.frac (92711009645534233801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P00AtanDown ^ 2) = (q11EdgeS000G021082P00AtanDown * q11EdgeS000G021082P00AtanDown) := pow_two q11EdgeS000G021082P00AtanDown
  have hBridge10 : (q11EdgeS000G021082P00AtanDown ^ 2) = N3.frac (92711009645534233801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (73879720319973715485905572628515101228037224780156666855531792382259687999575201 : Int) * (92711009645534233801 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (6849463463194454666363633899765639447973123674527091839818054310665536928344024653902900791015569001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082P00AtanP4 * (q11EdgeS000G021082P00AtanDown ^ 2)) = N3.frac (6849463463194454666363633899765639447973123674527091839818054310665536928344024653902900791015569001) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6849463463194454666363633899765639447973123674527091839818054310665536928344024653902900791015569001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (6849463463194454666363633899765639447973123674527091839818054310665536928344024653902900791015569001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082P00AtanP4 * (q11EdgeS000G021082P00AtanDown ^ 2)) = q11EdgeS000G021082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P00AtanDown ^ 2) 4 q11EdgeS000G021082P00AtanP4 q11EdgeS000G021082P00AtanP5 q11EdgeS000G021082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_bb398a91a5f01b95 : q11EdgeS000G021082P00AtanP6 = N3.frac (635020673202955403984507116676954793087072995261345275981658123392308502835617828199044715055814803171384168722582002801) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G021082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P00AtanP6_exact : (q11EdgeS000G021082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G021082P00AtanP6 := by
  have hBridge1 : q11EdgeS000G021082P00AtanP6 = N3.frac (635020673202955403984507116676954793087072995261345275981658123392308502835617828199044715055814803171384168722582002801) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_bb398a91a5f01b95
  have hBridge2 : q11EdgeS000G021082P00AtanP5 = N3.frac (6849463463194454666363633899765639447973123674527091839818054310665536928344024653902900791015569001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_015a99d7a1efb6aa
  have hBridge3 : q11EdgeS000G021082P00AtanDown = N3.frac (9628655651) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9628655651 : Int) * (9628655651 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (92711009645534233801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G021082P00AtanDown * q11EdgeS000G021082P00AtanDown) = N3.frac (92711009645534233801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P00AtanDown ^ 2) = (q11EdgeS000G021082P00AtanDown * q11EdgeS000G021082P00AtanDown) := pow_two q11EdgeS000G021082P00AtanDown
  have hBridge10 : (q11EdgeS000G021082P00AtanDown ^ 2) = N3.frac (92711009645534233801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6849463463194454666363633899765639447973123674527091839818054310665536928344024653902900791015569001 : Int) * (92711009645534233801 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (635020673202955403984507116676954793087072995261345275981658123392308502835617828199044715055814803171384168722582002801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082P00AtanP5 * (q11EdgeS000G021082P00AtanDown ^ 2)) = N3.frac (635020673202955403984507116676954793087072995261345275981658123392308502835617828199044715055814803171384168722582002801) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (635020673202955403984507116676954793087072995261345275981658123392308502835617828199044715055814803171384168722582002801 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (635020673202955403984507116676954793087072995261345275981658123392308502835617828199044715055814803171384168722582002801 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082P00AtanP5 * (q11EdgeS000G021082P00AtanDown ^ 2)) = q11EdgeS000G021082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P00AtanDown ^ 2) 5 q11EdgeS000G021082P00AtanP5 q11EdgeS000G021082P00AtanP6 q11EdgeS000G021082P00AtanP5_exact hBridge19
def q11EdgeS000G021082P00AtanSeries : QI := ⟨((330526143117907864235525724002443861900805488367525496285607567665256189206030871065698599895725451845413992030059138269183252746864296013601434915021361269 : Rat) / (45045 * 2 ^ 507)), ((330526143135073289461274135588520105705467314739500914899497887247495422456206547043226069684943903351073801074848895780656593820109201295658499762973208459 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G021082P00AtanShifted : QI := ⟨((330526143117907864235525724002443861900805488367525496285607567665256189206030871065698599895725451845413992030059138269183252746864296013601434915021361269 : Rat) / (45045 * 2 ^ 507)), ((330526143135073289461274135588520105705467314739500914899497887247495422456206547043226069684943903351073801074848895780656593820109201295658499762973208459 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G021082P00AtanPositive : QI := ⟨((559158921609771018617708696519454763778003820173136998733460683648938265512470466009059706561487424975430918430374203969277130164496381393917738501923635865109647698538721 : Rat) / (859165191650390625 * 2 ^ 507)), ((559158921610098423122868386131709717897626967555947189106944598020413590895718443955724465086935452267939589730927235571700699330920589254047430337202373276785211462274847 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G021082P00AtanValue : QI := ⟨((1707853483605 : Rat) / 1099511627776), ((1707853483607 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_1bf8bc15f5b786c1 : q11EdgeS000G021082P00AtanSeries.lo = N3.frac (330526143117907864235525724002443861900805488367525496285607567665256189206030871065698599895725451845413992030059138269183252746864296013601434915021361269) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G021082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bcad5de31e35dbe1 : q11EdgeS000G021082P00AtanSeries.hi = N3.frac (330526143135073289461274135588520105705467314739500914899497887247495422456206547043226069684943903351073801074848895780656593820109201295658499762973208459) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G021082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P00AtanSeries_exact : atser q11EdgeS000G021082P00AtanRatio = q11EdgeS000G021082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G021082P00AtanRatio q11EdgeS000G021082P00AtanDown q11EdgeS000G021082P00AtanUp q11EdgeS000G021082P00AtanH0 q11EdgeS000G021082P00AtanP6 q11EdgeS000G021082P00AtanSeries
    q11EdgeS000G021082P00AtanDown_exact q11EdgeS000G021082P00AtanUp_exact q11EdgeS000G021082P00AtanH0_exact q11EdgeS000G021082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082P00AtanDown = N3.frac (9628655651) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G021082P00AtanUp = N3.frac (19257311303) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G021082P00AtanH0 = N3.frac (8736895605044728655881013488574051783525742741153863730146872420474851875015164247775351679279480316533526229776566766797) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_31dd96dade94e8be
  have hBridge7 : q11EdgeS000G021082P00AtanP6 = N3.frac (635020673202955403984507116676954793087072995261345275981658123392308502835617828199044715055814803171384168722582002801) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_bb398a91a5f01b95
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (9628655651 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9628655651 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G021082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (9628655651 : Int) * (8736895605044728655881013488574051783525742741153863730146872420474851875015164247775351679279480316533526229776566766797 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (84124559239710990680210354910365767637411771548583380265762622191381230609752706945035304125206707758133806063294864066498733219847 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G021082P00AtanDown * q11EdgeS000G021082P00AtanH0) = N3.frac (84124559239710990680210354910365767637411771548583380265762622191381230609752706945035304125206707758133806063294864066498733219847) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (9628655651 : Int) * (635020673202955403984507116676954793087072995261345275981658123392308502835617828199044715055814803171384168722582002801 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (6114395393537460820476412365441277109929381130872648413442947062151406555763521125565079048423855984965600897662626652580746478451 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G021082P00AtanDown * q11EdgeS000G021082P00AtanP6) = N3.frac (6114395393537460820476412365441277109929381130872648413442947062151406555763521125565079048423855984965600897662626652580746478451) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (6114395393537460820476412365441277109929381130872648413442947062151406555763521125565079048423855984965600897662626652580746478451 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (6114395393537460820476412365441277109929381130872648413442947062151406555763521125565079048423855984965600897662626652580746478451 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G021082P00AtanDown * q11EdgeS000G021082P00AtanP6) / (13 : Rat)) = N3.frac (6114395393537460820476412365441277109929381130872648413442947062151406555763521125565079048423855984965600897662626652580746478451) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((84124559239710990680210354910365767637411771548583380265762622191381230609752706945035304125206707758133806063294864066498733219847 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (6114395393537460820476412365441277109929381130872648413442947062151406555763521125565079048423855984965600897662626652580746478451 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (330526143117907864235525724002443861900805488367525496285607567665256189206030871065698599895725451845413992030059138269183252746864296013601434915021361269 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G021082P00AtanDown * q11EdgeS000G021082P00AtanH0) - ((q11EdgeS000G021082P00AtanDown * q11EdgeS000G021082P00AtanP6) / (13 : Rat))) = N3.frac (330526143117907864235525724002443861900805488367525496285607567665256189206030871065698599895725451845413992030059138269183252746864296013601434915021361269) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((84124559239710990680210354910365767637411771548583380265762622191381230609752706945035304125206707758133806063294864066498733219847 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (6114395393537460820476412365441277109929381130872648413442947062151406555763521125565079048423855984965600897662626652580746478451 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (330526143117907864235568096762521076504291389905218004335979378276493136659536030688839309143156893046814158027864715591159064361085098016303819488117026699 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G021082P00AtanDown * q11EdgeS000G021082P00AtanH0) + ((q11EdgeS000G021082P00AtanDown * q11EdgeS000G021082P00AtanP6) / (13 : Rat))) = N3.frac (330526143117907864235568096762521076504291389905218004335979378276493136659536030688839309143156893046814158027864715591159064361085098016303819488117026699) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((19257311303 : Int) * 549755813888 - (9628655651 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G021082P00AtanUp - q11EdgeS000G021082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((330526143117907864235568096762521076504291389905218004335979378276493136659536030688839309143156893046814158027864715591159064361085098016303819488117026699 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (330526143135073289461274135588520105705467314739500914899497887247495422456206547043226069684943903351073801074848895780656593820109201295658499762973208459 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G021082P00AtanDown * q11EdgeS000G021082P00AtanH0) + ((q11EdgeS000G021082P00AtanDown * q11EdgeS000G021082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G021082P00AtanUp - q11EdgeS000G021082P00AtanDown)) = N3.frac (330526143135073289461274135588520105705467314739500914899497887247495422456206547043226069684943903351073801074848895780656593820109201295658499762973208459) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G021082P00AtanSeries.lo = N3.frac (330526143117907864235525724002443861900805488367525496285607567665256189206030871065698599895725451845413992030059138269183252746864296013601434915021361269) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1bf8bc15f5b786c1
  have hBridge52 : q11EdgeS000G021082P00AtanSeries.hi = N3.frac (330526143135073289461274135588520105705467314739500914899497887247495422456206547043226069684943903351073801074848895780656593820109201295658499762973208459) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bcad5de31e35dbe1
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (330526143117907864235525724002443861900805488367525496285607567665256189206030871065698599895725451845413992030059138269183252746864296013601434915021361269 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (330526143117907864235525724002443861900805488367525496285607567665256189206030871065698599895725451845413992030059138269183252746864296013601434915021361269 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G021082P00AtanDown * q11EdgeS000G021082P00AtanH0) - ((q11EdgeS000G021082P00AtanDown * q11EdgeS000G021082P00AtanP6) / (13 : Rat))) = q11EdgeS000G021082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (330526143135073289461274135588520105705467314739500914899497887247495422456206547043226069684943903351073801074848895780656593820109201295658499762973208459 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (330526143135073289461274135588520105705467314739500914899497887247495422456206547043226069684943903351073801074848895780656593820109201295658499762973208459 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G021082P00AtanDown * q11EdgeS000G021082P00AtanH0) + ((q11EdgeS000G021082P00AtanDown * q11EdgeS000G021082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G021082P00AtanUp - q11EdgeS000G021082P00AtanDown)) = q11EdgeS000G021082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_561be3d206ad0bc0 : q11EdgeS000G021082P00AtanShifted.lo = N3.frac (330526143117907864235525724002443861900805488367525496285607567665256189206030871065698599895725451845413992030059138269183252746864296013601434915021361269) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G021082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9e4fba2f6474001f : q11EdgeS000G021082P00AtanShifted.hi = N3.frac (330526143135073289461274135588520105705467314739500914899497887247495422456206547043226069684943903351073801074848895780656593820109201295658499762973208459) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G021082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P00AtanShifted_exact : atanS q11EdgeS000G021082P00AtanReduced = q11EdgeS000G021082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G021082P00AtanReduced q11EdgeS000G021082P00AtanRatio q11EdgeS000G021082P00AtanIndex q11EdgeS000G021082P00AtanSeries q11EdgeS000G021082P00AtanShifted
    q11EdgeS000G021082P00AtanIndex_exact q11EdgeS000G021082P00AtanRatio_exact q11EdgeS000G021082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082P00AtanSeries.lo = N3.frac (330526143117907864235525724002443861900805488367525496285607567665256189206030871065698599895725451845413992030059138269183252746864296013601434915021361269) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1bf8bc15f5b786c1
  have hBridge5 : q11EdgeS000G021082P00AtanSeries.hi = N3.frac (330526143135073289461274135588520105705467314739500914899497887247495422456206547043226069684943903351073801074848895780656593820109201295658499762973208459) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bcad5de31e35dbe1
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (330526143117907864235525724002443861900805488367525496285607567665256189206030871065698599895725451845413992030059138269183252746864296013601434915021361269 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (330526143117907864235525724002443861900805488367525496285607567665256189206030871065698599895725451845413992030059138269183252746864296013601434915021361269 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G021082P00AtanSeries.lo) = N3.frac (330526143117907864235525724002443861900805488367525496285607567665256189206030871065698599895725451845413992030059138269183252746864296013601434915021361269) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (330526143135073289461274135588520105705467314739500914899497887247495422456206547043226069684943903351073801074848895780656593820109201295658499762973208459 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (330526143135073289461274135588520105705467314739500914899497887247495422456206547043226069684943903351073801074848895780656593820109201295658499762973208459 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G021082P00AtanSeries.hi) = N3.frac (330526143135073289461274135588520105705467314739500914899497887247495422456206547043226069684943903351073801074848895780656593820109201295658499762973208459) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G021082P00AtanShifted.lo = N3.frac (330526143117907864235525724002443861900805488367525496285607567665256189206030871065698599895725451845413992030059138269183252746864296013601434915021361269) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_561be3d206ad0bc0
  have hBridge17 : q11EdgeS000G021082P00AtanShifted.hi = N3.frac (330526143135073289461274135588520105705467314739500914899497887247495422456206547043226069684943903351073801074848895780656593820109201295658499762973208459) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9e4fba2f6474001f
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (330526143117907864235525724002443861900805488367525496285607567665256189206030871065698599895725451845413992030059138269183252746864296013601434915021361269 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (330526143117907864235525724002443861900805488367525496285607567665256189206030871065698599895725451845413992030059138269183252746864296013601434915021361269 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G021082P00AtanSeries.lo) = q11EdgeS000G021082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (330526143135073289461274135588520105705467314739500914899497887247495422456206547043226069684943903351073801074848895780656593820109201295658499762973208459 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (330526143135073289461274135588520105705467314739500914899497887247495422456206547043226069684943903351073801074848895780656593820109201295658499762973208459 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G021082P00AtanSeries.hi) = q11EdgeS000G021082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G021082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_f5a5b7d7341aedb5 : q11EdgeS000G021082P00AtanPositive.lo = N3.frac (559158921609771018617708696519454763778003820173136998733460683648938265512470466009059706561487424975430918430374203969277130164496381393917738501923635865109647698538721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G021082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_145dd9738340d379 : q11EdgeS000G021082P00AtanPositive.hi = N3.frac (559158921610098423122868386131709717897626967555947189106944598020413590895718443955724465086935452267939589730927235571700699330920589254047430337202373276785211462274847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G021082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P00AtanPositive_exact : atanP q11EdgeS000G021082P00AtanMagnitude = q11EdgeS000G021082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G021082P00AtanMagnitude q11EdgeS000G021082P00AtanReduced q11EdgeS000G021082P00AtanShifted q11EdgeS000G021082P00AtanPositive
    q11EdgeS000G021082P00AtanReduced_exact q11EdgeS000G021082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082P00AtanMagnitude = N3.frac (673840985617378417191) (11801935787500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11801935787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11801935787499999999 rfl
  have hInt7 : (1 : Int) * 11801935787500000000 < (673840985617378417191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 662039049829878417190 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G021082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G021082P00AtanShifted.lo = N3.frac (330526143117907864235525724002443861900805488367525496285607567665256189206030871065698599895725451845413992030059138269183252746864296013601434915021361269) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_561be3d206ad0bc0
  have hBridge24 : q11EdgeS000G021082P00AtanShifted.hi = N3.frac (330526143135073289461274135588520105705467314739500914899497887247495422456206547043226069684943903351073801074848895780656593820109201295658499762973208459) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9e4fba2f6474001f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (330526143135073289461274135588520105705467314739500914899497887247495422456206547043226069684943903351073801074848895780656593820109201295658499762973208459 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (559158921609771018617708696519454763778003820173136998733460683648938265512470466009059706561487424975430918430374203969277130164496381393917738501923635865109647698538721 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G021082P00AtanShifted.hi) = N3.frac (559158921609771018617708696519454763778003820173136998733460683648938265512470466009059706561487424975430918430374203969277130164496381393917738501923635865109647698538721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (330526143117907864235525724002443861900805488367525496285607567665256189206030871065698599895725451845413992030059138269183252746864296013601434915021361269 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (559158921610098423122868386131709717897626967555947189106944598020413590895718443955724465086935452267939589730927235571700699330920589254047430337202373276785211462274847 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G021082P00AtanShifted.lo) = N3.frac (559158921610098423122868386131709717897626967555947189106944598020413590895718443955724465086935452267939589730927235571700699330920589254047430337202373276785211462274847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G021082P00AtanPositive.lo = N3.frac (559158921609771018617708696519454763778003820173136998733460683648938265512470466009059706561487424975430918430374203969277130164496381393917738501923635865109647698538721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f5a5b7d7341aedb5
  have hBridge46 : q11EdgeS000G021082P00AtanPositive.hi = N3.frac (559158921610098423122868386131709717897626967555947189106944598020413590895718443955724465086935452267939589730927235571700699330920589254047430337202373276785211462274847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_145dd9738340d379
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (559158921609771018617708696519454763778003820173136998733460683648938265512470466009059706561487424975430918430374203969277130164496381393917738501923635865109647698538721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (559158921609771018617708696519454763778003820173136998733460683648938265512470466009059706561487424975430918430374203969277130164496381393917738501923635865109647698538721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G021082P00AtanShifted.hi) = q11EdgeS000G021082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (559158921610098423122868386131709717897626967555947189106944598020413590895718443955724465086935452267939589730927235571700699330920589254047430337202373276785211462274847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (559158921610098423122868386131709717897626967555947189106944598020413590895718443955724465086935452267939589730927235571700699330920589254047430337202373276785211462274847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G021082P00AtanShifted.lo) = q11EdgeS000G021082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G021082P00AtanValue_exact : atanI q11EdgeS000G021082P00AtanArgument = q11EdgeS000G021082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G021082P00AtanArgument q11EdgeS000G021082P00AtanMagnitude q11EdgeS000G021082P00AtanPositive q11EdgeS000G021082P00AtanValue
    q11EdgeS000G021082P00AtanMagnitude_exact q11EdgeS000G021082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082P00AtanArgument = N3.frac (673840985617378417191) (11801935787500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11801935787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11801935787499999999 rfl
  have hInt7 : (0 : Int) * 11801935787500000000 ≤ (673840985617378417191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 673840985617378417191 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G021082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G021082P00AtanPositive.lo = N3.frac (559158921609771018617708696519454763778003820173136998733460683648938265512470466009059706561487424975430918430374203969277130164496381393917738501923635865109647698538721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f5a5b7d7341aedb5
  have hBridge10 : q11EdgeS000G021082P00AtanPositive.hi = N3.frac (559158921610098423122868386131709717897626967555947189106944598020413590895718443955724465086935452267939589730927235571700699330920589254047430337202373276785211462274847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_145dd9738340d379
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1707853483605 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (559158921609771018617708696519454763778003820173136998733460683648938265512470466009059706561487424975430918430374203969277130164496381393917738501923635865109647698538721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 234062636359074290131614112971605652424641104842132336293193316652188508123547792636369873846900311856635580074130935091617009265812054938094146570906705742201263275114496 rfl
  have hInt13 : (559158921609771018617708696519454763778003820173136998733460683648938265512470466009059706561487424975430918430374203969277130164496381393917738501923635865109647698538721 : Int) * 1099511627776 < ((1707853483605 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 125922422070324417228601047901439278756019639698907344962360539978403159012801243800927248489086877496054094453520293908896153139240209539657766332568494257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G021082P00AtanPositive.lo) = N3.frac (1707853483605) 1099511627776 := root129_rdn_cert (1707853483605 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1707853483607 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (559158921610098423122868386131709717897626967555947189106944598020413590895718443955724465086935452267939589730927235571700699330920589254047430337202373276785211462274847 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 234062638339001699160761834085604523805966979090836733770674414775832114985117512688406759585196394769944611738787906893908076483330990736923667860899647210190240871350271 rfl
  have hInt17 : (559158921610098423122868386131709717897626967555947189106944598020413590895718443955724465086935452267939589730927235571700699330920589254047430337202373276785211462274847 : Int) * 1099511627776 ≤ (1707853483607 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 125922420090397008199453326787440407374693765450202947484879441854759552151231523748890362750790794582745062788863322106605085921721273740828245042575552789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G021082P00AtanPositive.hi) = N3.frac (1707853483607) 1099511627776 := root129_rup_cert (1707853483607 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G021082P00AtanValue.lo = N3.frac (1707853483605) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G021082P00AtanValue.hi = N3.frac (1707853483607) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1707853483605 : Int) * 1099511627776 = (1707853483605 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G021082P00AtanPositive.lo) = q11EdgeS000G021082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1707853483607 : Int) * 1099511627776 = (1707853483607 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G021082P00AtanPositive.hi) = q11EdgeS000G021082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G021082P00 : EV := ⟨⟨((-484767475461 : Rat) / 1099511627776), ((-484767475457 : Rat) / 1099511627776)⟩, ⟨((1689446014159 : Rat) / 2199023255552), ((1689446014161 : Rat) / 2199023255552)⟩, ⟨((1707853483605 : Rat) / 1099511627776), ((1707853483607 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G021082P00AtU_exact : edge q11EdgeS000G021082P00U q11EdgeS000G021082Y = q11EdgeS000G021082P00 := by
  refine q11Edge082_exact q11EdgeS000G021082P00U q11EdgeS000G021082Y q11EdgeS000G021082P00LogArgument q11EdgeS000G021082P00AtanArgument q11EdgeS000G021082P00LogValue q11EdgeS000G021082P00AtanValue q11EdgeS000G021082P00
    q11EdgeS000G021082P00LogArgument_exact q11EdgeS000G021082P00AtanArgument_exact q11EdgeS000G021082P00LogValue_exact q11EdgeS000G021082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082P00U = N3.frac (673840985617378417191) (312584993459824045000) := rfl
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
  have hInt18 : (0 : Int) * 312584993459824045000 ≤ (673840985617378417191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 673840985617378417191 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G021082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62516998691964809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62516998691964808 rfl
  have hInt22 : (0 : Int) * 62516998691964809 ≤ (2360387157500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2360387157500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G021082P00LogValue.lo = N3.frac (1689446014159) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G021082P00LogValue.hi = N3.frac (1689446014161) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1689446014159 : Int) * (2199023255552 : Int) = (1689446014159 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P00LogValue.lo) = N3.frac (1689446014159) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1689446014161 : Int) * (2199023255552 : Int) = (1689446014161 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P00LogValue.hi) = N3.frac (1689446014161) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G021082P00AtanValue.lo = N3.frac (1707853483605) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G021082P00AtanValue.hi = N3.frac (1707853483607) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1689446014159 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-509577241393 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P00LogValue.lo) - (1 : Rat)) = N3.frac (-509577241393) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (687381669954722899552989347840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (673840985617378417191 : Int) * (-509577241393 : Int) * (687381669954722899552989347840000 : Int) = (-343374030588443882832766467987063 : Int) * 312584993459824045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G021082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P00LogValue.lo) - (1 : Rat))) = N3.frac (-343374030588443882832766467987063) (687381669954722899552989347840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62516998691964809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2148067718608509061103091712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2360387157500000 : Int) * (1707853483605 : Int) * (2148067718608509061103091712 : Int) = (125974857174777462587109375 : Int) * 62516998691964809 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G021082Y * q11EdgeS000G021082P00AtanValue.lo) = N3.frac (125974857174777462587109375) (2148067718608509061103091712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (687381669954722899552989347840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2148067718608509061103091712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (687381669954722899552989347840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-343374030588443882832766467987063 : Int) * 2148067718608509061103091712 + (125974857174777462587109375 : Int) * 687381669954722899552989347840000) * (687381669954722899552989347840000 : Int) = (-303062076292515094804891467987063 : Int) * 687381669954722899552989347840000 * 2148067718608509061103091712 := rfl
  have hBridge57 : ((q11EdgeS000G021082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082P00AtanValue.lo)) = N3.frac (-303062076292515094804891467987063) (687381669954722899552989347840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1689446014161 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-509577241391 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P00LogValue.hi) - (1 : Rat)) = N3.frac (-509577241391) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (687381669954722899552989347840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (673840985617378417191 : Int) * (-509577241391 : Int) * (687381669954722899552989347840000 : Int) = (-343374030587096200861531711152681 : Int) * 312584993459824045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G021082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P00LogValue.hi) - (1 : Rat))) = N3.frac (-343374030587096200861531711152681) (687381669954722899552989347840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62516998691964809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2148067718608509061103091712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2360387157500000 : Int) * (1707853483607 : Int) * (2148067718608509061103091712 : Int) = (125974857174924986784453125 : Int) * 62516998691964809 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G021082Y * q11EdgeS000G021082P00AtanValue.hi) = N3.frac (125974857174924986784453125) (2148067718608509061103091712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (687381669954722899552989347840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2148067718608509061103091712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (687381669954722899552989347840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-343374030587096200861531711152681 : Int) * 2148067718608509061103091712 + (125974857174924986784453125 : Int) * 687381669954722899552989347840000) * (687381669954722899552989347840000 : Int) = (-303062076291120205090506711152681 : Int) * 687381669954722899552989347840000 * 2148067718608509061103091712 := rfl
  have hBridge77 : ((q11EdgeS000G021082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082P00AtanValue.hi)) = N3.frac (-303062076291120205090506711152681) (687381669954722899552989347840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (687381669954722899552989347840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-484767475461 : Int) * 687381669954722899552989347840000 ≤ (-303062076292515094804891467987063 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 559763176131352454751760114778112 rfl
  have hInt80 : (-303062076292515094804891467987063 : Int) * 1099511627776 < ((-484767475461 : Int)+1) * 687381669954722899552989347840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127618493823370444801229233061887 rfl
  have hBridge81 : (rdn ((q11EdgeS000G021082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082P00AtanValue.lo))) = N3.frac (-484767475461) 1099511627776 := root129_rdn_cert (-484767475461 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (687381669954722899552989347840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-484767475457 : Int)-1) * 687381669954722899552989347840000 < (-303062076291120205090506711152681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31315626698367465426085734252543 rfl
  have hInt84 : (-303062076291120205090506711152681 : Int) * 1099511627776 ≤ (-484767475457 : Int) * 687381669954722899552989347840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 656066043256355434126903613587456 rfl
  have hBridge85 : (rup ((q11EdgeS000G021082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082P00AtanValue.hi))) = N3.frac (-484767475457) 1099511627776 := root129_rup_cert (-484767475457 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G021082P00.g.lo = N3.frac (-484767475461) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-484767475461 : Int) * 1099511627776 = (-484767475461 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G021082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082P00AtanValue.lo))) = q11EdgeS000G021082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G021082P00.g.hi = N3.frac (-484767475457) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-484767475457 : Int) * 1099511627776 = (-484767475457 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G021082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082P00AtanValue.hi))) = q11EdgeS000G021082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G021082P00.l.lo = N3.frac (1689446014159) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1689446014159 : Int) * 2199023255552 = (1689446014159 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P00LogValue.lo) = q11EdgeS000G021082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G021082P00.l.hi = N3.frac (1689446014161) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1689446014161 : Int) * 2199023255552 = (1689446014161 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P00LogValue.hi) = q11EdgeS000G021082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G021082P00.a.lo = N3.frac (1707853483605) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1707853483605 : Int) * 1099511627776 = (1707853483605 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G021082P00AtanValue.lo = q11EdgeS000G021082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G021082P00.a.hi = N3.frac (1707853483607) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1707853483607 : Int) * 1099511627776 = (1707853483607 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G021082P00AtanValue.hi = q11EdgeS000G021082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G021082P00_exact : edge (q11EdgeS000G021082X - pinnedEdge 0) q11EdgeS000G021082Y = q11EdgeS000G021082P00 := by
  rw [q11EdgeS000G021082P00U_exact]
  exact q11EdgeS000G021082P00AtU_exact

end Li2Lean.P0.Q11Data
end
