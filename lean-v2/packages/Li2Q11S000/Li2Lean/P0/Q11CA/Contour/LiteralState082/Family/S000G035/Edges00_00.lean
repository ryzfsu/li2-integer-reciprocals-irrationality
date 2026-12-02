/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G035.Coordinates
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
def q11EdgeS000G035082P00U : Rat := ((107805157797941424879 : Rat) / 50037086961665605000)
def q11EdgeS000G035082P00LogArgument : Rat := ((11631676434622580767504119543928800164641 : Rat) / 2503710071609286086054795840016025000000)
def q11EdgeS000G035082P00AtanArgument : Rat := ((107805157797941424879 : Rat) / 3118394905000000000)
theorem q11EdgeS000G035082P00U_exact : q11EdgeS000G035082X - pinnedEdge 0 = q11EdgeS000G035082P00U := by
  have hBridge1 : q11EdgeS000G035082X = N3.frac (120314429538357826129) (50037086961665605000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((120314429538357826129 : Int) * 32 - (8 : Int) * 50037086961665605000) * (50037086961665605000 : Int) = (107805157797941424879 : Int) * 50037086961665605000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G035082X - pinnedEdge 0) = N3.frac (107805157797941424879) (50037086961665605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G035082P00U = N3.frac (107805157797941424879) (50037086961665605000) := rfl
  have hInt9 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (107805157797941424879 : Int) * 50037086961665605000 = (107805157797941424879 : Int) * 50037086961665605000 := rfl
  have hBridge12 : (q11EdgeS000G035082X - pinnedEdge 0) = q11EdgeS000G035082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G035082P00LogArgument_exact : q11EdgeS000G035082P00U ^ 2 + q11EdgeS000G035082Y ^ 2 = q11EdgeS000G035082P00LogArgument := by
  have hBridge1 : q11EdgeS000G035082P00U = N3.frac (107805157797941424879) (50037086961665605000) := rfl
  have hInt2 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (107805157797941424879 : Int) * (107805157797941424879 : Int) * (2503710071609286086054795840016025000000 : Int) = (11621952047839050808479119543928800164641 : Int) * 50037086961665605000 * 50037086961665605000 := rfl
  have hBridge6 : (q11EdgeS000G035082P00U * q11EdgeS000G035082P00U) = N3.frac (11621952047839050808479119543928800164641) (2503710071609286086054795840016025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P00U ^ 2) = (q11EdgeS000G035082P00U * q11EdgeS000G035082P00U) := pow_two q11EdgeS000G035082P00U
  have hBridge8 : (q11EdgeS000G035082P00U ^ 2) = N3.frac (11621952047839050808479119543928800164641) (2503710071609286086054795840016025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082Y = N3.frac (623678981000000) (10007417392333121) := rfl
  have hInt10 : (10007417392333121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10007417392333121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100148402864371443442191833600641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (623678981000000 : Int) * (623678981000000 : Int) * (100148402864371443442191833600641 : Int) = (388975471341198361000000000000 : Int) * 10007417392333121 * 10007417392333121 := rfl
  have hBridge14 : (q11EdgeS000G035082Y * q11EdgeS000G035082Y) = N3.frac (388975471341198361000000000000) (100148402864371443442191833600641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G035082Y ^ 2) = (q11EdgeS000G035082Y * q11EdgeS000G035082Y) := pow_two q11EdgeS000G035082Y
  have hBridge16 : (q11EdgeS000G035082Y ^ 2) = N3.frac (388975471341198361000000000000) (100148402864371443442191833600641) := hBridge15.trans hBridge14
  have hInt17 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (100148402864371443442191833600641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((11621952047839050808479119543928800164641 : Int) * 100148402864371443442191833600641 + (388975471341198361000000000000 : Int) * 2503710071609286086054795840016025000000) * (2503710071609286086054795840016025000000 : Int) = (11631676434622580767504119543928800164641 : Int) * 2503710071609286086054795840016025000000 * 100148402864371443442191833600641 := rfl
  have hBridge21 : ((q11EdgeS000G035082P00U ^ 2) + (q11EdgeS000G035082Y ^ 2)) = N3.frac (11631676434622580767504119543928800164641) (2503710071609286086054795840016025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G035082P00LogArgument = N3.frac (11631676434622580767504119543928800164641) (2503710071609286086054795840016025000000) := rfl
  have hInt23 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11631676434622580767504119543928800164641 : Int) * 2503710071609286086054795840016025000000 = (11631676434622580767504119543928800164641 : Int) * 2503710071609286086054795840016025000000 := rfl
  have hBridge26 : ((q11EdgeS000G035082P00U ^ 2) + (q11EdgeS000G035082Y ^ 2)) = q11EdgeS000G035082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G035082P00AtanArgument_exact : q11EdgeS000G035082P00U / q11EdgeS000G035082Y = q11EdgeS000G035082P00AtanArgument := by
  have hBridge1 : q11EdgeS000G035082P00U = N3.frac (107805157797941424879) (50037086961665605000) := rfl
  have hBridge2 : q11EdgeS000G035082Y = N3.frac (623678981000000) (10007417392333121) := rfl
  have hInt3 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10007417392333121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3118394905000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (623678981000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (107805157797941424879 : Int) * 10007417392333121 * (3118394905000000000 : Int) = (107805157797941424879 : Int) * 50037086961665605000 * (623678981000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G035082P00U / q11EdgeS000G035082Y) = N3.frac (107805157797941424879) (3118394905000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G035082P00AtanArgument = N3.frac (107805157797941424879) (3118394905000000000) := rfl
  have hInt10 : (3118394905000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3118394905000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (107805157797941424879 : Int) * 3118394905000000000 = (107805157797941424879 : Int) * 3118394905000000000 := rfl
  have hBridge13 : (q11EdgeS000G035082P00U / q11EdgeS000G035082Y) = q11EdgeS000G035082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G035082P00LogK : Int := 2
def q11EdgeS000G035082P00LogDown : Rat := ((319255303245 : Rat) / 274877906944)
def q11EdgeS000G035082P00LogUp : Rat := ((1277021212981 : Rat) / 1099511627776)
def q11EdgeS000G035082P00LogY : Rat := ((44377396301 : Rat) / 594133210189)
theorem q11EdgeS000G035082P00LogK_exact : logRed q11EdgeS000G035082P00LogArgument = q11EdgeS000G035082P00LogK := by
  have hBridge1 : q11EdgeS000G035082P00LogArgument = N3.frac (11631676434622580767504119543928800164641) (2503710071609286086054795840016025000000) := rfl
  have hInt2 : (2503710071609286086054795840016025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-52558584699929970437325722829524419039 : Int) * 11631676434622580767504119543928800164641 + (244175417123414078553526264038464676203 : Int) * 2503710071609286086054795840016025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G035082P00LogArgument.num = (11631676434622580767504119543928800164641 : Int) ∧ q11EdgeS000G035082P00LogArgument.den = (2503710071609286086054795840016025000000 : Nat) := N3.canonical hInt2 (-52558584699929970437325722829524419039) (244175417123414078553526264038464676203) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 11631676434622580767504119543928800164641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (11631676434622580767504119543928800164641 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 11631676434622580767504119543928800164641 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 2503710071609286086054795840016025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2503710071609286086054795840016025000000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2503710071609286086054795840016025000000 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (20029680572874288688438366720128200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11631676434622580767504119543928800164641 : Int) * 1 * (20029680572874288688438366720128200000000 : Int) = (11631676434622580767504119543928800164641 : Int) * 2503710071609286086054795840016025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS000G035082P00LogArgument / pow2z (3 : Int)) = N3.frac (11631676434622580767504119543928800164641) (20029680572874288688438366720128200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (20029680572874288688438366720128200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20029680572874288688438366720128199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (11631676434622580767504119543928800164641 : Int) * 3 ≤ (4 : Int) * 20029680572874288688438366720128200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45223692987629412451241108248726399506077 rfl
  have hBridge42 : (q11EdgeS000G035082P00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (20029680572874288688438366720128200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20029680572874288688438366720128199999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (11631676434622580767504119543928800164641 : Int) * 3 < (2 : Int) * 20029680572874288688438366720128200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5164331841880835074364374808469999506076 rfl
  have hBridge46 : (q11EdgeS000G035082P00LogArgument / pow2z (3 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (133 : Int) - 130 = 3 := rfl
  have he : (Nat.log2 q11EdgeS000G035082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G035082P00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 11631676434622580767504119543928800164641 : Int) - (Nat.log2 2503710071609286086054795840016025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS000G035082P00LogArgument 3 he hBridge42 hBridge46
theorem q11EdgeS000G035082P00LogDown_exact : rdn (q11EdgeS000G035082P00LogArgument / pow2z q11EdgeS000G035082P00LogK) = q11EdgeS000G035082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G035082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G035082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G035082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P00LogArgument = N3.frac (11631676434622580767504119543928800164641) (2503710071609286086054795840016025000000) := rfl
  have hInt10 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10014840286437144344219183360064100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11631676434622580767504119543928800164641 : Int) * 1 * (10014840286437144344219183360064100000000 : Int) = (11631676434622580767504119543928800164641 : Int) * 2503710071609286086054795840016025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082P00LogArgument / pow2z q11EdgeS000G035082P00LogK) = N3.frac (11631676434622580767504119543928800164641) (10014840286437144344219183360064100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (10014840286437144344219183360064100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1277021212980 : Int) * 10014840286437144344219183360064100000000 ≤ (11631676434622580767504119543928800164641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8681110902357699076760734719024708668416 rfl
  have hInt18 : (11631676434622580767504119543928800164641 : Int) * 1099511627776 < ((1277021212980 : Int)+1) * 10014840286437144344219183360064100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1333729384079445267458448641039391331583 rfl
  have hBridge19 : (rdn (q11EdgeS000G035082P00LogArgument / pow2z q11EdgeS000G035082P00LogK)) = N3.frac (1277021212980) 1099511627776 := root129_rdn_cert (1277021212980 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G035082P00LogDown = N3.frac (319255303245) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1277021212980 : Int) * 274877906944 = (319255303245 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G035082P00LogArgument / pow2z q11EdgeS000G035082P00LogK)) = q11EdgeS000G035082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G035082P00LogUp_exact : rup (q11EdgeS000G035082P00LogArgument / pow2z q11EdgeS000G035082P00LogK) = q11EdgeS000G035082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G035082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G035082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G035082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P00LogArgument = N3.frac (11631676434622580767504119543928800164641) (2503710071609286086054795840016025000000) := rfl
  have hInt10 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10014840286437144344219183360064100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11631676434622580767504119543928800164641 : Int) * 1 * (10014840286437144344219183360064100000000 : Int) = (11631676434622580767504119543928800164641 : Int) * 2503710071609286086054795840016025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082P00LogArgument / pow2z q11EdgeS000G035082P00LogK) = N3.frac (11631676434622580767504119543928800164641) (10014840286437144344219183360064100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (10014840286437144344219183360064100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1277021212981 : Int)-1) * 10014840286437144344219183360064100000000 < (11631676434622580767504119543928800164641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8681110902357699076760734719024708668415 rfl
  have hInt18 : (11631676434622580767504119543928800164641 : Int) * 1099511627776 ≤ (1277021212981 : Int) * 10014840286437144344219183360064100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1333729384079445267458448641039391331584 rfl
  have hBridge19 : (rup (q11EdgeS000G035082P00LogArgument / pow2z q11EdgeS000G035082P00LogK)) = N3.frac (1277021212981) 1099511627776 := root129_rup_cert (1277021212981 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G035082P00LogUp = N3.frac (1277021212981) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1277021212981 : Int) * 1099511627776 = (1277021212981 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G035082P00LogArgument / pow2z q11EdgeS000G035082P00LogK)) = q11EdgeS000G035082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G035082P00LogY_exact : logCoordinate q11EdgeS000G035082P00LogDown = q11EdgeS000G035082P00LogY := by
  have hBridge1 : q11EdgeS000G035082P00LogDown = N3.frac (319255303245) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((319255303245 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (44377396301 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS000G035082P00LogDown - (1 : Rat)) = N3.frac (44377396301) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((319255303245 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (594133210189 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS000G035082P00LogDown + (1 : Rat)) = N3.frac (594133210189) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (594133210189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (594133210189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44377396301 : Int) * 274877906944 * (594133210189 : Int) = (44377396301 : Int) * 274877906944 * (594133210189 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G035082P00LogDown - (1 : Rat)) / (q11EdgeS000G035082P00LogDown + (1 : Rat))) = N3.frac (44377396301) (594133210189) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G035082P00LogDown = ((q11EdgeS000G035082P00LogDown - (1 : Rat)) / (q11EdgeS000G035082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G035082P00LogDown = N3.frac (44377396301) (594133210189) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G035082P00LogY = N3.frac (44377396301) (594133210189) := rfl
  have hInt23 : (594133210189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (594133210189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44377396301 : Int) * 594133210189 = (44377396301 : Int) * 594133210189 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G035082P00LogDown = q11EdgeS000G035082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G035082P00LogH0 : Rat := ((2718022753331399359159448211499343381790716459549326280113887663921692563438470974220042837671974100959234566338731331284 : Rat) / 2712960599515115465231462655136306137734953772260053638042757410224477688323111613628468082899777728739267136216537587495)
def q11EdgeS000G035082P00LogH1 : Rat := ((2570465040463186561994055342285739271756404048722330009208338137455548584964536403055749822812389 : Rat) / 7685565514632836292022933402215381200795391484892602839370493156040677560366613281324894883014095)
def q11EdgeS000G035082P00LogH2 : Rat := ((4371927022017993488025817397603171444558381321201895453496642747147198624 : Rat) / 21772493596210221109922500874980160365189243455809167728641495799570928695)
def q11EdgeS000G035082P00LogH3 : Rat := ((12389663071577788940908013499812852796879612236639 : Rat) / 86351234283574532878743425307806411367238615239813)
def q11EdgeS000G035082P00LogH4 : Rat := ((3900661165666455063916340 : Rat) / 34946432873499158888156379)
def q11EdgeS000G035082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G035082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G035082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G035082P00LogP1 : Rat := ((1969353302456008482601 : Rat) / 352994271449486453415721)
def q11EdgeS000G035082P00LogP2 : Rat := ((3878352429894386826108521533208066519725201 : Rat) / 124604955676153727097753860473025124628049949841)
def q11EdgeS000G035082P00LogP3 : Rat := ((7637846165900795813810157259022479807770217167236661943509727801 : Rat) / 43984835547899436585702021969656889626644936274361955007356557170850361)
def q11EdgeS000G035082P00LogP4 : Rat := ((15041617570467694680807098006549092633628628769244065313620450779136823456816554490401 : Rat) / 15526394979056234933379663438818951920798770676550712806809077082910459717912350063282615925281)
def q11EdgeS000G035082P00LogP5 : Rat := ((29622259236680877408148808125520477003097160000717373898897420718110174921908527047040277117286792830013001 : Rat) / 5480728483868920131780732636639002298454452065171825531399509919645409471359821441673672894747025714624782093366742601)
def q11EdgeS000G035082P00LogP6 : Rat := ((58336694053965486929727360415921421600389748135771134565861891393587260190876270508523270157567590857160521126831377117112295601 : Rat) / 1934665758175757929823926201933177939198474670477114758543949574471402216297821332812807680748108014048332883825459046239499867523999853830321)
theorem q11EdgeS000G035082P00LogH6_exact : hsum (q11EdgeS000G035082P00LogY ^ 2) 6 0 = q11EdgeS000G035082P00LogH6 := by
  have hBridge1 : q11EdgeS000G035082P00LogY = N3.frac (44377396301) (594133210189) := rfl
  have hInt2 : (594133210189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594133210189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (352994271449486453415721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44377396301 : Int) * (44377396301 : Int) * (352994271449486453415721 : Int) = (1969353302456008482601 : Int) * 594133210189 * 594133210189 := rfl
  have hBridge6 : (q11EdgeS000G035082P00LogY * q11EdgeS000G035082P00LogY) = N3.frac (1969353302456008482601) (352994271449486453415721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P00LogY ^ 2) = (q11EdgeS000G035082P00LogY * q11EdgeS000G035082P00LogY) := pow_two q11EdgeS000G035082P00LogY
  have hBridge8 : (q11EdgeS000G035082P00LogY ^ 2) = N3.frac (1969353302456008482601) (352994271449486453415721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G035082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G035082P00LogH5_exact : hsum (q11EdgeS000G035082P00LogY ^ 2) 5 1 = q11EdgeS000G035082P00LogH5 := by
  have hBridge1 : q11EdgeS000G035082P00LogY = N3.frac (44377396301) (594133210189) := rfl
  have hInt2 : (594133210189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594133210189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (352994271449486453415721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44377396301 : Int) * (44377396301 : Int) * (352994271449486453415721 : Int) = (1969353302456008482601 : Int) * 594133210189 * 594133210189 := rfl
  have hBridge6 : (q11EdgeS000G035082P00LogY * q11EdgeS000G035082P00LogY) = N3.frac (1969353302456008482601) (352994271449486453415721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P00LogY ^ 2) = (q11EdgeS000G035082P00LogY * q11EdgeS000G035082P00LogY) := pow_two q11EdgeS000G035082P00LogY
  have hBridge8 : (q11EdgeS000G035082P00LogY ^ 2) = N3.frac (1969353302456008482601) (352994271449486453415721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (352994271449486453415721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1969353302456008482601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 352994271449486453415721 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G035082P00LogY ^ 2) * q11EdgeS000G035082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G035082P00LogY ^ 2) * q11EdgeS000G035082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G035082P00LogY ^ 2) * q11EdgeS000G035082P00LogH6)) = q11EdgeS000G035082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082P00LogY ^ 2) 5 0 q11EdgeS000G035082P00LogH6 q11EdgeS000G035082P00LogH5 q11EdgeS000G035082P00LogH6_exact hBridge32
theorem q11EdgeS000G035082P00LogH4_exact : hsum (q11EdgeS000G035082P00LogY ^ 2) 4 2 = q11EdgeS000G035082P00LogH4 := by
  have hBridge1 : q11EdgeS000G035082P00LogY = N3.frac (44377396301) (594133210189) := rfl
  have hInt2 : (594133210189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594133210189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (352994271449486453415721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44377396301 : Int) * (44377396301 : Int) * (352994271449486453415721 : Int) = (1969353302456008482601 : Int) * 594133210189 * 594133210189 := rfl
  have hBridge6 : (q11EdgeS000G035082P00LogY * q11EdgeS000G035082P00LogY) = N3.frac (1969353302456008482601) (352994271449486453415721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P00LogY ^ 2) = (q11EdgeS000G035082P00LogY * q11EdgeS000G035082P00LogY) := pow_two q11EdgeS000G035082P00LogY
  have hBridge8 : (q11EdgeS000G035082P00LogY ^ 2) = N3.frac (1969353302456008482601) (352994271449486453415721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P00LogH4 = N3.frac (3900661165666455063916340) (34946432873499158888156379) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (352994271449486453415721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3882936985944350987572931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1969353302456008482601 : Int) * (1 : Int) * (3882936985944350987572931 : Int) = (1969353302456008482601 : Int) * 352994271449486453415721 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G035082P00LogY ^ 2) * q11EdgeS000G035082P00LogH5) = N3.frac (1969353302456008482601) (3882936985944350987572931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3882936985944350987572931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34946432873499158888156379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3882936985944350987572931 + (1969353302456008482601 : Int) * 9) * (34946432873499158888156379 : Int) = (3900661165666455063916340 : Int) * 9 * 3882936985944350987572931 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G035082P00LogY ^ 2) * q11EdgeS000G035082P00LogH5)) = N3.frac (3900661165666455063916340) (34946432873499158888156379) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (34946432873499158888156379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34946432873499158888156379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3900661165666455063916340 : Int) * 34946432873499158888156379 = (3900661165666455063916340 : Int) * 34946432873499158888156379 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G035082P00LogY ^ 2) * q11EdgeS000G035082P00LogH5)) = q11EdgeS000G035082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082P00LogY ^ 2) 4 1 q11EdgeS000G035082P00LogH5 q11EdgeS000G035082P00LogH4 q11EdgeS000G035082P00LogH5_exact hBridge32
theorem q11EdgeS000G035082P00LogH3_exact : hsum (q11EdgeS000G035082P00LogY ^ 2) 3 3 = q11EdgeS000G035082P00LogH3 := by
  have hBridge1 : q11EdgeS000G035082P00LogY = N3.frac (44377396301) (594133210189) := rfl
  have hInt2 : (594133210189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594133210189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (352994271449486453415721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44377396301 : Int) * (44377396301 : Int) * (352994271449486453415721 : Int) = (1969353302456008482601 : Int) * 594133210189 * 594133210189 := rfl
  have hBridge6 : (q11EdgeS000G035082P00LogY * q11EdgeS000G035082P00LogY) = N3.frac (1969353302456008482601) (352994271449486453415721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P00LogY ^ 2) = (q11EdgeS000G035082P00LogY * q11EdgeS000G035082P00LogY) := pow_two q11EdgeS000G035082P00LogY
  have hBridge8 : (q11EdgeS000G035082P00LogY ^ 2) = N3.frac (1969353302456008482601) (352994271449486453415721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P00LogH3 = N3.frac (12389663071577788940908013499812852796879612236639) (86351234283574532878743425307806411367238615239813) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082P00LogH4 = N3.frac (3900661165666455063916340) (34946432873499158888156379) := rfl
  have hInt19 : (352994271449486453415721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34946432873499158888156379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12335890611939218982677632186829487338176945034259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1969353302456008482601 : Int) * (3900661165666455063916340 : Int) * (12335890611939218982677632186829487338176945034259 : Int) = (7681779948367136890054473283337922671809600340 : Int) * 352994271449486453415721 * 34946432873499158888156379 := rfl
  have hBridge23 : ((q11EdgeS000G035082P00LogY ^ 2) * q11EdgeS000G035082P00LogH4) = N3.frac (7681779948367136890054473283337922671809600340) (12335890611939218982677632186829487338176945034259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12335890611939218982677632186829487338176945034259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (86351234283574532878743425307806411367238615239813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12335890611939218982677632186829487338176945034259 + (7681779948367136890054473283337922671809600340 : Int) * 7) * (86351234283574532878743425307806411367238615239813 : Int) = (12389663071577788940908013499812852796879612236639 : Int) * 7 * 12335890611939218982677632186829487338176945034259 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G035082P00LogY ^ 2) * q11EdgeS000G035082P00LogH4)) = N3.frac (12389663071577788940908013499812852796879612236639) (86351234283574532878743425307806411367238615239813) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (86351234283574532878743425307806411367238615239813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (86351234283574532878743425307806411367238615239813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12389663071577788940908013499812852796879612236639 : Int) * 86351234283574532878743425307806411367238615239813 = (12389663071577788940908013499812852796879612236639 : Int) * 86351234283574532878743425307806411367238615239813 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G035082P00LogY ^ 2) * q11EdgeS000G035082P00LogH4)) = q11EdgeS000G035082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082P00LogY ^ 2) 3 2 q11EdgeS000G035082P00LogH4 q11EdgeS000G035082P00LogH3 q11EdgeS000G035082P00LogH4_exact hBridge32
theorem q11EdgeS000G035082P00LogH2_exact : hsum (q11EdgeS000G035082P00LogY ^ 2) 2 4 = q11EdgeS000G035082P00LogH2 := by
  have hBridge1 : q11EdgeS000G035082P00LogY = N3.frac (44377396301) (594133210189) := rfl
  have hInt2 : (594133210189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594133210189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (352994271449486453415721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44377396301 : Int) * (44377396301 : Int) * (352994271449486453415721 : Int) = (1969353302456008482601 : Int) * 594133210189 * 594133210189 := rfl
  have hBridge6 : (q11EdgeS000G035082P00LogY * q11EdgeS000G035082P00LogY) = N3.frac (1969353302456008482601) (352994271449486453415721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P00LogY ^ 2) = (q11EdgeS000G035082P00LogY * q11EdgeS000G035082P00LogY) := pow_two q11EdgeS000G035082P00LogY
  have hBridge8 : (q11EdgeS000G035082P00LogY ^ 2) = N3.frac (1969353302456008482601) (352994271449486453415721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P00LogH2 = N3.frac (4371927022017993488025817397603171444558381321201895453496642747147198624) (21772493596210221109922500874980160365189243455809167728641495799570928695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082P00LogH3 = N3.frac (12389663071577788940908013499812852796879612236639) (86351234283574532878743425307806411367238615239813) := rfl
  have hInt19 : (352994271449486453415721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (86351234283574532878743425307806411367238615239813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4354498719242044221984500174996032073037848691161833545728299159914185739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1969353302456008482601 : Int) * (12389663071577788940908013499812852796879612236639 : Int) * (4354498719242044221984500174996032073037848691161833545728299159914185739 : Int) = (3485660555189853208263444521427874304106526008012381553668717446602577 : Int) * 352994271449486453415721 * 86351234283574532878743425307806411367238615239813 := rfl
  have hBridge23 : ((q11EdgeS000G035082P00LogY ^ 2) * q11EdgeS000G035082P00LogH3) = N3.frac (3485660555189853208263444521427874304106526008012381553668717446602577) (4354498719242044221984500174996032073037848691161833545728299159914185739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4354498719242044221984500174996032073037848691161833545728299159914185739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21772493596210221109922500874980160365189243455809167728641495799570928695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4354498719242044221984500174996032073037848691161833545728299159914185739 + (3485660555189853208263444521427874304106526008012381553668717446602577 : Int) * 5) * (21772493596210221109922500874980160365189243455809167728641495799570928695 : Int) = (4371927022017993488025817397603171444558381321201895453496642747147198624 : Int) * 5 * 4354498719242044221984500174996032073037848691161833545728299159914185739 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G035082P00LogY ^ 2) * q11EdgeS000G035082P00LogH3)) = N3.frac (4371927022017993488025817397603171444558381321201895453496642747147198624) (21772493596210221109922500874980160365189243455809167728641495799570928695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21772493596210221109922500874980160365189243455809167728641495799570928695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21772493596210221109922500874980160365189243455809167728641495799570928695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4371927022017993488025817397603171444558381321201895453496642747147198624 : Int) * 21772493596210221109922500874980160365189243455809167728641495799570928695 = (4371927022017993488025817397603171444558381321201895453496642747147198624 : Int) * 21772493596210221109922500874980160365189243455809167728641495799570928695 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G035082P00LogY ^ 2) * q11EdgeS000G035082P00LogH3)) = q11EdgeS000G035082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082P00LogY ^ 2) 2 3 q11EdgeS000G035082P00LogH3 q11EdgeS000G035082P00LogH2 q11EdgeS000G035082P00LogH3_exact hBridge32
theorem q11EdgeS000G035082P00LogH1_exact : hsum (q11EdgeS000G035082P00LogY ^ 2) 1 5 = q11EdgeS000G035082P00LogH1 := by
  have hBridge1 : q11EdgeS000G035082P00LogY = N3.frac (44377396301) (594133210189) := rfl
  have hInt2 : (594133210189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594133210189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (352994271449486453415721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44377396301 : Int) * (44377396301 : Int) * (352994271449486453415721 : Int) = (1969353302456008482601 : Int) * 594133210189 * 594133210189 := rfl
  have hBridge6 : (q11EdgeS000G035082P00LogY * q11EdgeS000G035082P00LogY) = N3.frac (1969353302456008482601) (352994271449486453415721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P00LogY ^ 2) = (q11EdgeS000G035082P00LogY * q11EdgeS000G035082P00LogY) := pow_two q11EdgeS000G035082P00LogY
  have hBridge8 : (q11EdgeS000G035082P00LogY ^ 2) = N3.frac (1969353302456008482601) (352994271449486453415721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P00LogH1 = N3.frac (2570465040463186561994055342285739271756404048722330009208338137455548584964536403055749822812389) (7685565514632836292022933402215381200795391484892602839370493156040677560366613281324894883014095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082P00LogH2 = N3.frac (4371927022017993488025817397603171444558381321201895453496642747147198624) (21772493596210221109922500874980160365189243455809167728641495799570928695) := rfl
  have hInt19 : (352994271449486453415721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21772493596210221109922500874980160365189243455809167728641495799570928695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7685565514632836292022933402215381200795391484892602839370493156040677560366613281324894883014095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1969353302456008482601 : Int) * (4371927022017993488025817397603171444558381321201895453496642747147198624 : Int) * (7685565514632836292022933402215381200795391484892602839370493156040677560366613281324894883014095 : Int) = (8609868918907797986410874880612204824606887091462396084840418775322731508998642614118195141024 : Int) * 352994271449486453415721 * 21772493596210221109922500874980160365189243455809167728641495799570928695 := rfl
  have hBridge23 : ((q11EdgeS000G035082P00LogY ^ 2) * q11EdgeS000G035082P00LogH2) = N3.frac (8609868918907797986410874880612204824606887091462396084840418775322731508998642614118195141024) (7685565514632836292022933402215381200795391484892602839370493156040677560366613281324894883014095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7685565514632836292022933402215381200795391484892602839370493156040677560366613281324894883014095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7685565514632836292022933402215381200795391484892602839370493156040677560366613281324894883014095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7685565514632836292022933402215381200795391484892602839370493156040677560366613281324894883014095 + (8609868918907797986410874880612204824606887091462396084840418775322731508998642614118195141024 : Int) * 3) * (7685565514632836292022933402215381200795391484892602839370493156040677560366613281324894883014095 : Int) = (2570465040463186561994055342285739271756404048722330009208338137455548584964536403055749822812389 : Int) * 3 * 7685565514632836292022933402215381200795391484892602839370493156040677560366613281324894883014095 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G035082P00LogY ^ 2) * q11EdgeS000G035082P00LogH2)) = N3.frac (2570465040463186561994055342285739271756404048722330009208338137455548584964536403055749822812389) (7685565514632836292022933402215381200795391484892602839370493156040677560366613281324894883014095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7685565514632836292022933402215381200795391484892602839370493156040677560366613281324894883014095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7685565514632836292022933402215381200795391484892602839370493156040677560366613281324894883014095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2570465040463186561994055342285739271756404048722330009208338137455548584964536403055749822812389 : Int) * 7685565514632836292022933402215381200795391484892602839370493156040677560366613281324894883014095 = (2570465040463186561994055342285739271756404048722330009208338137455548584964536403055749822812389 : Int) * 7685565514632836292022933402215381200795391484892602839370493156040677560366613281324894883014095 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G035082P00LogY ^ 2) * q11EdgeS000G035082P00LogH2)) = q11EdgeS000G035082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082P00LogY ^ 2) 1 4 q11EdgeS000G035082P00LogH2 q11EdgeS000G035082P00LogH1 q11EdgeS000G035082P00LogH2_exact hBridge32
theorem q11EdgeS000G035082P00LogH0_exact : hsum (q11EdgeS000G035082P00LogY ^ 2) 0 6 = q11EdgeS000G035082P00LogH0 := by
  have hBridge1 : q11EdgeS000G035082P00LogY = N3.frac (44377396301) (594133210189) := rfl
  have hInt2 : (594133210189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594133210189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (352994271449486453415721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44377396301 : Int) * (44377396301 : Int) * (352994271449486453415721 : Int) = (1969353302456008482601 : Int) * 594133210189 * 594133210189 := rfl
  have hBridge6 : (q11EdgeS000G035082P00LogY * q11EdgeS000G035082P00LogY) = N3.frac (1969353302456008482601) (352994271449486453415721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P00LogY ^ 2) = (q11EdgeS000G035082P00LogY * q11EdgeS000G035082P00LogY) := pow_two q11EdgeS000G035082P00LogY
  have hBridge8 : (q11EdgeS000G035082P00LogY ^ 2) = N3.frac (1969353302456008482601) (352994271449486453415721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P00LogH0 = N3.frac (2718022753331399359159448211499343381790716459549326280113887663921692563438470974220042837671974100959234566338731331284) (2712960599515115465231462655136306137734953772260053638042757410224477688323111613628468082899777728739267136216537587495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082P00LogH1 = N3.frac (2570465040463186561994055342285739271756404048722330009208338137455548584964536403055749822812389) (7685565514632836292022933402215381200795391484892602839370493156040677560366613281324894883014095) := rfl
  have hInt19 : (352994271449486453415721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7685565514632836292022933402215381200795391484892602839370493156040677560366613281324894883014095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2712960599515115465231462655136306137734953772260053638042757410224477688323111613628468082899777728739267136216537587495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1969353302456008482601 : Int) * (2570465040463186561994055342285739271756404048722330009208338137455548584964536403055749822812389 : Int) * (2712960599515115465231462655136306137734953772260053638042757410224477688323111613628468082899777728739267136216537587495 : Int) = (5062153816283893927985556363037244055762687289272642071130253697214875115359360591574754772196372219967430122193743789 : Int) * 352994271449486453415721 * 7685565514632836292022933402215381200795391484892602839370493156040677560366613281324894883014095 := rfl
  have hBridge23 : ((q11EdgeS000G035082P00LogY ^ 2) * q11EdgeS000G035082P00LogH1) = N3.frac (5062153816283893927985556363037244055762687289272642071130253697214875115359360591574754772196372219967430122193743789) (2712960599515115465231462655136306137734953772260053638042757410224477688323111613628468082899777728739267136216537587495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2712960599515115465231462655136306137734953772260053638042757410224477688323111613628468082899777728739267136216537587495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2712960599515115465231462655136306137734953772260053638042757410224477688323111613628468082899777728739267136216537587495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2712960599515115465231462655136306137734953772260053638042757410224477688323111613628468082899777728739267136216537587495 + (5062153816283893927985556363037244055762687289272642071130253697214875115359360591574754772196372219967430122193743789 : Int) * 1) * (2712960599515115465231462655136306137734953772260053638042757410224477688323111613628468082899777728739267136216537587495 : Int) = (2718022753331399359159448211499343381790716459549326280113887663921692563438470974220042837671974100959234566338731331284 : Int) * 1 * 2712960599515115465231462655136306137734953772260053638042757410224477688323111613628468082899777728739267136216537587495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G035082P00LogY ^ 2) * q11EdgeS000G035082P00LogH1)) = N3.frac (2718022753331399359159448211499343381790716459549326280113887663921692563438470974220042837671974100959234566338731331284) (2712960599515115465231462655136306137734953772260053638042757410224477688323111613628468082899777728739267136216537587495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2712960599515115465231462655136306137734953772260053638042757410224477688323111613628468082899777728739267136216537587495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2712960599515115465231462655136306137734953772260053638042757410224477688323111613628468082899777728739267136216537587495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2718022753331399359159448211499343381790716459549326280113887663921692563438470974220042837671974100959234566338731331284 : Int) * 2712960599515115465231462655136306137734953772260053638042757410224477688323111613628468082899777728739267136216537587495 = (2718022753331399359159448211499343381790716459549326280113887663921692563438470974220042837671974100959234566338731331284 : Int) * 2712960599515115465231462655136306137734953772260053638042757410224477688323111613628468082899777728739267136216537587495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G035082P00LogY ^ 2) * q11EdgeS000G035082P00LogH1)) = q11EdgeS000G035082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082P00LogY ^ 2) 0 5 q11EdgeS000G035082P00LogH1 q11EdgeS000G035082P00LogH0 q11EdgeS000G035082P00LogH1_exact hBridge32
theorem q11EdgeS000G035082P00LogP0_exact : (q11EdgeS000G035082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G035082P00LogP0 := by
  have hBridge1 : q11EdgeS000G035082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G035082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G035082P00LogP1_exact : (q11EdgeS000G035082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G035082P00LogP1 := by
  have hBridge1 : q11EdgeS000G035082P00LogP1 = N3.frac (1969353302456008482601) (352994271449486453415721) := rfl
  have hBridge2 : q11EdgeS000G035082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G035082P00LogY = N3.frac (44377396301) (594133210189) := rfl
  have hInt4 : (594133210189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (594133210189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (352994271449486453415721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44377396301 : Int) * (44377396301 : Int) * (352994271449486453415721 : Int) = (1969353302456008482601 : Int) * 594133210189 * 594133210189 := rfl
  have hBridge8 : (q11EdgeS000G035082P00LogY * q11EdgeS000G035082P00LogY) = N3.frac (1969353302456008482601) (352994271449486453415721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P00LogY ^ 2) = (q11EdgeS000G035082P00LogY * q11EdgeS000G035082P00LogY) := pow_two q11EdgeS000G035082P00LogY
  have hBridge10 : (q11EdgeS000G035082P00LogY ^ 2) = N3.frac (1969353302456008482601) (352994271449486453415721) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (352994271449486453415721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (352994271449486453415721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1969353302456008482601 : Int) * (352994271449486453415721 : Int) = (1969353302456008482601 : Int) * 1 * 352994271449486453415721 := rfl
  have hBridge15 : (q11EdgeS000G035082P00LogP0 * (q11EdgeS000G035082P00LogY ^ 2)) = N3.frac (1969353302456008482601) (352994271449486453415721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (352994271449486453415721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (352994271449486453415721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1969353302456008482601 : Int) * 352994271449486453415721 = (1969353302456008482601 : Int) * 352994271449486453415721 := rfl
  have hBridge19 : (q11EdgeS000G035082P00LogP0 * (q11EdgeS000G035082P00LogY ^ 2)) = q11EdgeS000G035082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P00LogY ^ 2) 0 q11EdgeS000G035082P00LogP0 q11EdgeS000G035082P00LogP1 q11EdgeS000G035082P00LogP0_exact hBridge19
theorem q11EdgeS000G035082P00LogP2_exact : (q11EdgeS000G035082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G035082P00LogP2 := by
  have hBridge1 : q11EdgeS000G035082P00LogP2 = N3.frac (3878352429894386826108521533208066519725201) (124604955676153727097753860473025124628049949841) := rfl
  have hBridge2 : q11EdgeS000G035082P00LogP1 = N3.frac (1969353302456008482601) (352994271449486453415721) := rfl
  have hBridge3 : q11EdgeS000G035082P00LogY = N3.frac (44377396301) (594133210189) := rfl
  have hInt4 : (594133210189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (594133210189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (352994271449486453415721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44377396301 : Int) * (44377396301 : Int) * (352994271449486453415721 : Int) = (1969353302456008482601 : Int) * 594133210189 * 594133210189 := rfl
  have hBridge8 : (q11EdgeS000G035082P00LogY * q11EdgeS000G035082P00LogY) = N3.frac (1969353302456008482601) (352994271449486453415721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P00LogY ^ 2) = (q11EdgeS000G035082P00LogY * q11EdgeS000G035082P00LogY) := pow_two q11EdgeS000G035082P00LogY
  have hBridge10 : (q11EdgeS000G035082P00LogY ^ 2) = N3.frac (1969353302456008482601) (352994271449486453415721) := hBridge9.trans hBridge8
  have hInt11 : (352994271449486453415721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (352994271449486453415721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (124604955676153727097753860473025124628049949841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1969353302456008482601 : Int) * (1969353302456008482601 : Int) * (124604955676153727097753860473025124628049949841 : Int) = (3878352429894386826108521533208066519725201 : Int) * 352994271449486453415721 * 352994271449486453415721 := rfl
  have hBridge15 : (q11EdgeS000G035082P00LogP1 * (q11EdgeS000G035082P00LogY ^ 2)) = N3.frac (3878352429894386826108521533208066519725201) (124604955676153727097753860473025124628049949841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (124604955676153727097753860473025124628049949841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (124604955676153727097753860473025124628049949841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3878352429894386826108521533208066519725201 : Int) * 124604955676153727097753860473025124628049949841 = (3878352429894386826108521533208066519725201 : Int) * 124604955676153727097753860473025124628049949841 := rfl
  have hBridge19 : (q11EdgeS000G035082P00LogP1 * (q11EdgeS000G035082P00LogY ^ 2)) = q11EdgeS000G035082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P00LogY ^ 2) 1 q11EdgeS000G035082P00LogP1 q11EdgeS000G035082P00LogP2 q11EdgeS000G035082P00LogP1_exact hBridge19
theorem q11EdgeS000G035082P00LogP3_exact : (q11EdgeS000G035082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G035082P00LogP3 := by
  have hBridge1 : q11EdgeS000G035082P00LogP3 = N3.frac (7637846165900795813810157259022479807770217167236661943509727801) (43984835547899436585702021969656889626644936274361955007356557170850361) := rfl
  have hBridge2 : q11EdgeS000G035082P00LogP2 = N3.frac (3878352429894386826108521533208066519725201) (124604955676153727097753860473025124628049949841) := rfl
  have hBridge3 : q11EdgeS000G035082P00LogY = N3.frac (44377396301) (594133210189) := rfl
  have hInt4 : (594133210189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (594133210189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (352994271449486453415721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44377396301 : Int) * (44377396301 : Int) * (352994271449486453415721 : Int) = (1969353302456008482601 : Int) * 594133210189 * 594133210189 := rfl
  have hBridge8 : (q11EdgeS000G035082P00LogY * q11EdgeS000G035082P00LogY) = N3.frac (1969353302456008482601) (352994271449486453415721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P00LogY ^ 2) = (q11EdgeS000G035082P00LogY * q11EdgeS000G035082P00LogY) := pow_two q11EdgeS000G035082P00LogY
  have hBridge10 : (q11EdgeS000G035082P00LogY ^ 2) = N3.frac (1969353302456008482601) (352994271449486453415721) := hBridge9.trans hBridge8
  have hInt11 : (124604955676153727097753860473025124628049949841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (352994271449486453415721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (43984835547899436585702021969656889626644936274361955007356557170850361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3878352429894386826108521533208066519725201 : Int) * (1969353302456008482601 : Int) * (43984835547899436585702021969656889626644936274361955007356557170850361 : Int) = (7637846165900795813810157259022479807770217167236661943509727801 : Int) * 124604955676153727097753860473025124628049949841 * 352994271449486453415721 := rfl
  have hBridge15 : (q11EdgeS000G035082P00LogP2 * (q11EdgeS000G035082P00LogY ^ 2)) = N3.frac (7637846165900795813810157259022479807770217167236661943509727801) (43984835547899436585702021969656889626644936274361955007356557170850361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (43984835547899436585702021969656889626644936274361955007356557170850361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (43984835547899436585702021969656889626644936274361955007356557170850361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7637846165900795813810157259022479807770217167236661943509727801 : Int) * 43984835547899436585702021969656889626644936274361955007356557170850361 = (7637846165900795813810157259022479807770217167236661943509727801 : Int) * 43984835547899436585702021969656889626644936274361955007356557170850361 := rfl
  have hBridge19 : (q11EdgeS000G035082P00LogP2 * (q11EdgeS000G035082P00LogY ^ 2)) = q11EdgeS000G035082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P00LogY ^ 2) 2 q11EdgeS000G035082P00LogP2 q11EdgeS000G035082P00LogP3 q11EdgeS000G035082P00LogP2_exact hBridge19
theorem q11EdgeS000G035082P00LogP4_exact : (q11EdgeS000G035082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G035082P00LogP4 := by
  have hBridge1 : q11EdgeS000G035082P00LogP4 = N3.frac (15041617570467694680807098006549092633628628769244065313620450779136823456816554490401) (15526394979056234933379663438818951920798770676550712806809077082910459717912350063282615925281) := rfl
  have hBridge2 : q11EdgeS000G035082P00LogP3 = N3.frac (7637846165900795813810157259022479807770217167236661943509727801) (43984835547899436585702021969656889626644936274361955007356557170850361) := rfl
  have hBridge3 : q11EdgeS000G035082P00LogY = N3.frac (44377396301) (594133210189) := rfl
  have hInt4 : (594133210189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (594133210189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (352994271449486453415721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44377396301 : Int) * (44377396301 : Int) * (352994271449486453415721 : Int) = (1969353302456008482601 : Int) * 594133210189 * 594133210189 := rfl
  have hBridge8 : (q11EdgeS000G035082P00LogY * q11EdgeS000G035082P00LogY) = N3.frac (1969353302456008482601) (352994271449486453415721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P00LogY ^ 2) = (q11EdgeS000G035082P00LogY * q11EdgeS000G035082P00LogY) := pow_two q11EdgeS000G035082P00LogY
  have hBridge10 : (q11EdgeS000G035082P00LogY ^ 2) = N3.frac (1969353302456008482601) (352994271449486453415721) := hBridge9.trans hBridge8
  have hInt11 : (43984835547899436585702021969656889626644936274361955007356557170850361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (352994271449486453415721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15526394979056234933379663438818951920798770676550712806809077082910459717912350063282615925281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7637846165900795813810157259022479807770217167236661943509727801 : Int) * (1969353302456008482601 : Int) * (15526394979056234933379663438818951920798770676550712806809077082910459717912350063282615925281 : Int) = (15041617570467694680807098006549092633628628769244065313620450779136823456816554490401 : Int) * 43984835547899436585702021969656889626644936274361955007356557170850361 * 352994271449486453415721 := rfl
  have hBridge15 : (q11EdgeS000G035082P00LogP3 * (q11EdgeS000G035082P00LogY ^ 2)) = N3.frac (15041617570467694680807098006549092633628628769244065313620450779136823456816554490401) (15526394979056234933379663438818951920798770676550712806809077082910459717912350063282615925281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15526394979056234933379663438818951920798770676550712806809077082910459717912350063282615925281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15526394979056234933379663438818951920798770676550712806809077082910459717912350063282615925281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15041617570467694680807098006549092633628628769244065313620450779136823456816554490401 : Int) * 15526394979056234933379663438818951920798770676550712806809077082910459717912350063282615925281 = (15041617570467694680807098006549092633628628769244065313620450779136823456816554490401 : Int) * 15526394979056234933379663438818951920798770676550712806809077082910459717912350063282615925281 := rfl
  have hBridge19 : (q11EdgeS000G035082P00LogP3 * (q11EdgeS000G035082P00LogY ^ 2)) = q11EdgeS000G035082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P00LogY ^ 2) 3 q11EdgeS000G035082P00LogP3 q11EdgeS000G035082P00LogP4 q11EdgeS000G035082P00LogP3_exact hBridge19
theorem q11EdgeS000G035082P00LogP5_exact : (q11EdgeS000G035082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G035082P00LogP5 := by
  have hBridge1 : q11EdgeS000G035082P00LogP5 = N3.frac (29622259236680877408148808125520477003097160000717373898897420718110174921908527047040277117286792830013001) (5480728483868920131780732636639002298454452065171825531399509919645409471359821441673672894747025714624782093366742601) := rfl
  have hBridge2 : q11EdgeS000G035082P00LogP4 = N3.frac (15041617570467694680807098006549092633628628769244065313620450779136823456816554490401) (15526394979056234933379663438818951920798770676550712806809077082910459717912350063282615925281) := rfl
  have hBridge3 : q11EdgeS000G035082P00LogY = N3.frac (44377396301) (594133210189) := rfl
  have hInt4 : (594133210189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (594133210189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (352994271449486453415721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44377396301 : Int) * (44377396301 : Int) * (352994271449486453415721 : Int) = (1969353302456008482601 : Int) * 594133210189 * 594133210189 := rfl
  have hBridge8 : (q11EdgeS000G035082P00LogY * q11EdgeS000G035082P00LogY) = N3.frac (1969353302456008482601) (352994271449486453415721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P00LogY ^ 2) = (q11EdgeS000G035082P00LogY * q11EdgeS000G035082P00LogY) := pow_two q11EdgeS000G035082P00LogY
  have hBridge10 : (q11EdgeS000G035082P00LogY ^ 2) = N3.frac (1969353302456008482601) (352994271449486453415721) := hBridge9.trans hBridge8
  have hInt11 : (15526394979056234933379663438818951920798770676550712806809077082910459717912350063282615925281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (352994271449486453415721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5480728483868920131780732636639002298454452065171825531399509919645409471359821441673672894747025714624782093366742601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15041617570467694680807098006549092633628628769244065313620450779136823456816554490401 : Int) * (1969353302456008482601 : Int) * (5480728483868920131780732636639002298454452065171825531399509919645409471359821441673672894747025714624782093366742601 : Int) = (29622259236680877408148808125520477003097160000717373898897420718110174921908527047040277117286792830013001 : Int) * 15526394979056234933379663438818951920798770676550712806809077082910459717912350063282615925281 * 352994271449486453415721 := rfl
  have hBridge15 : (q11EdgeS000G035082P00LogP4 * (q11EdgeS000G035082P00LogY ^ 2)) = N3.frac (29622259236680877408148808125520477003097160000717373898897420718110174921908527047040277117286792830013001) (5480728483868920131780732636639002298454452065171825531399509919645409471359821441673672894747025714624782093366742601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5480728483868920131780732636639002298454452065171825531399509919645409471359821441673672894747025714624782093366742601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5480728483868920131780732636639002298454452065171825531399509919645409471359821441673672894747025714624782093366742601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29622259236680877408148808125520477003097160000717373898897420718110174921908527047040277117286792830013001 : Int) * 5480728483868920131780732636639002298454452065171825531399509919645409471359821441673672894747025714624782093366742601 = (29622259236680877408148808125520477003097160000717373898897420718110174921908527047040277117286792830013001 : Int) * 5480728483868920131780732636639002298454452065171825531399509919645409471359821441673672894747025714624782093366742601 := rfl
  have hBridge19 : (q11EdgeS000G035082P00LogP4 * (q11EdgeS000G035082P00LogY ^ 2)) = q11EdgeS000G035082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P00LogY ^ 2) 4 q11EdgeS000G035082P00LogP4 q11EdgeS000G035082P00LogP5 q11EdgeS000G035082P00LogP4_exact hBridge19
theorem q11EdgeS000G035082P00LogP6_exact : (q11EdgeS000G035082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G035082P00LogP6 := by
  have hBridge1 : q11EdgeS000G035082P00LogP6 = N3.frac (58336694053965486929727360415921421600389748135771134565861891393587260190876270508523270157567590857160521126831377117112295601) (1934665758175757929823926201933177939198474670477114758543949574471402216297821332812807680748108014048332883825459046239499867523999853830321) := rfl
  have hBridge2 : q11EdgeS000G035082P00LogP5 = N3.frac (29622259236680877408148808125520477003097160000717373898897420718110174921908527047040277117286792830013001) (5480728483868920131780732636639002298454452065171825531399509919645409471359821441673672894747025714624782093366742601) := rfl
  have hBridge3 : q11EdgeS000G035082P00LogY = N3.frac (44377396301) (594133210189) := rfl
  have hInt4 : (594133210189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (594133210189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (352994271449486453415721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44377396301 : Int) * (44377396301 : Int) * (352994271449486453415721 : Int) = (1969353302456008482601 : Int) * 594133210189 * 594133210189 := rfl
  have hBridge8 : (q11EdgeS000G035082P00LogY * q11EdgeS000G035082P00LogY) = N3.frac (1969353302456008482601) (352994271449486453415721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P00LogY ^ 2) = (q11EdgeS000G035082P00LogY * q11EdgeS000G035082P00LogY) := pow_two q11EdgeS000G035082P00LogY
  have hBridge10 : (q11EdgeS000G035082P00LogY ^ 2) = N3.frac (1969353302456008482601) (352994271449486453415721) := hBridge9.trans hBridge8
  have hInt11 : (5480728483868920131780732636639002298454452065171825531399509919645409471359821441673672894747025714624782093366742601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (352994271449486453415721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1934665758175757929823926201933177939198474670477114758543949574471402216297821332812807680748108014048332883825459046239499867523999853830321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29622259236680877408148808125520477003097160000717373898897420718110174921908527047040277117286792830013001 : Int) * (1969353302456008482601 : Int) * (1934665758175757929823926201933177939198474670477114758543949574471402216297821332812807680748108014048332883825459046239499867523999853830321 : Int) = (58336694053965486929727360415921421600389748135771134565861891393587260190876270508523270157567590857160521126831377117112295601 : Int) * 5480728483868920131780732636639002298454452065171825531399509919645409471359821441673672894747025714624782093366742601 * 352994271449486453415721 := rfl
  have hBridge15 : (q11EdgeS000G035082P00LogP5 * (q11EdgeS000G035082P00LogY ^ 2)) = N3.frac (58336694053965486929727360415921421600389748135771134565861891393587260190876270508523270157567590857160521126831377117112295601) (1934665758175757929823926201933177939198474670477114758543949574471402216297821332812807680748108014048332883825459046239499867523999853830321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1934665758175757929823926201933177939198474670477114758543949574471402216297821332812807680748108014048332883825459046239499867523999853830321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1934665758175757929823926201933177939198474670477114758543949574471402216297821332812807680748108014048332883825459046239499867523999853830321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (58336694053965486929727360415921421600389748135771134565861891393587260190876270508523270157567590857160521126831377117112295601 : Int) * 1934665758175757929823926201933177939198474670477114758543949574471402216297821332812807680748108014048332883825459046239499867523999853830321 = (58336694053965486929727360415921421600389748135771134565861891393587260190876270508523270157567590857160521126831377117112295601 : Int) * 1934665758175757929823926201933177939198474670477114758543949574471402216297821332812807680748108014048332883825459046239499867523999853830321 := rfl
  have hBridge19 : (q11EdgeS000G035082P00LogP5 * (q11EdgeS000G035082P00LogY ^ 2)) = q11EdgeS000G035082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P00LogY ^ 2) 5 q11EdgeS000G035082P00LogP5 q11EdgeS000G035082P00LogP6 q11EdgeS000G035082P00LogP5_exact hBridge19
def q11EdgeS000G035082P00LogPositive : QI := ⟨((1688804168009 : Rat) / 1099511627776), ((1688804168011 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G035082P00LogPositive_exact : logPos q11EdgeS000G035082P00LogArgument q11EdgeS000G035082P00LogK = q11EdgeS000G035082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G035082P00LogArgument q11EdgeS000G035082P00LogK q11EdgeS000G035082P00LogDown q11EdgeS000G035082P00LogUp q11EdgeS000G035082P00LogY q11EdgeS000G035082P00LogH0 q11EdgeS000G035082P00LogP6 q11EdgeS000G035082P00LogPositive
    q11EdgeS000G035082P00LogDown_exact q11EdgeS000G035082P00LogUp_exact q11EdgeS000G035082P00LogY_exact q11EdgeS000G035082P00LogH0_exact q11EdgeS000G035082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082P00LogDown = N3.frac (319255303245) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G035082P00LogUp = N3.frac (1277021212981) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G035082P00LogY = N3.frac (44377396301) (594133210189) := rfl
  have hBridge7 : q11EdgeS000G035082P00LogH0 = N3.frac (2718022753331399359159448211499343381790716459549326280113887663921692563438470974220042837671974100959234566338731331284) (2712960599515115465231462655136306137734953772260053638042757410224477688323111613628468082899777728739267136216537587495) := rfl
  have hBridge8 : q11EdgeS000G035082P00LogP6 = N3.frac (58336694053965486929727360415921421600389748135771134565861891393587260190876270508523270157567590857160521126831377117112295601) (1934665758175757929823926201933177939198474670477114758543949574471402216297821332812807680748108014048332883825459046239499867523999853830321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (319255303245 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 319255303244 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G035082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (594133210189 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 594133210188 rfl
  have hInt15 : (0 : Int) * 594133210189 ≤ (44377396301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44377396301 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G035082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (594133210189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2712960599515115465231462655136306137734953772260053638042757410224477688323111613628468082899777728739267136216537587495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1611859990106189548186969123220002994975932073946380885699671714978036900069216103286429584451571517930428027419560220688985812986555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (44377396301 : Int) * (2718022753331399359159448211499343381790716459549326280113887663921692563438470974220042837671974100959234566338731331284 : Int) * (1611859990106189548186969123220002994975932073946380885699671714978036900069216103286429584451571517930428027419560220688985812986555 : Int) = (120618772879722677348316267530192026655008171368144088190168128275648050718393609652448395384565806919276136596031754893955387180484 : Int) * 594133210189 * 2712960599515115465231462655136306137734953772260053638042757410224477688323111613628468082899777728739267136216537587495 := rfl
  have hBridge21 : (q11EdgeS000G035082P00LogY * q11EdgeS000G035082P00LogH0) = N3.frac (120618772879722677348316267530192026655008171368144088190168128275648050718393609652448395384565806919276136596031754893955387180484) (1611859990106189548186969123220002994975932073946380885699671714978036900069216103286429584451571517930428027419560220688985812986555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1611859990106189548186969123220002994975932073946380885699671714978036900069216103286429584451571517930428027419560220688985812986555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1611859990106189548186969123220002994975932073946380885699671714978036900069216103286429584451571517930428027419560220688985812986555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (120618772879722677348316267530192026655008171368144088190168128275648050718393609652448395384565806919276136596031754893955387180484 : Int) * (1611859990106189548186969123220002994975932073946380885699671714978036900069216103286429584451571517930428027419560220688985812986555 : Int) = (241237545759445354696632535060384053310016342736288176380336256551296101436787219304896790769131613838552273192063509787910774360968 : Int) * 1 * 1611859990106189548186969123220002994975932073946380885699671714978036900069216103286429584451571517930428027419560220688985812986555 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G035082P00LogY * q11EdgeS000G035082P00LogH0)) = N3.frac (241237545759445354696632535060384053310016342736288176380336256551296101436787219304896790769131613838552273192063509787910774360968) (1611859990106189548186969123220002994975932073946380885699671714978036900069216103286429584451571517930428027419560220688985812986555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (594133210189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1934665758175757929823926201933177939198474670477114758543949574471402216297821332812807680748108014048332883825459046239499867523999853830321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1149449177547698631324462257894389266682545213582772135752266376123634721545233923350839988377149267474653526070911977908824244825874260157775383434340669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44377396301 : Int) * (58336694053965486929727360415921421600389748135771134565861891393587260190876270508523270157567590857160521126831377117112295601 : Int) * (1149449177547698631324462257894389266682545213582772135752266376123634721545233923350839988377149267474653526070911977908824244825874260157775383434340669 : Int) = (2588830590923016694056946811060005116435797509078691592865652740006643015515317160813615958062863693662036729617079106727675230605435971901 : Int) * 594133210189 * 1934665758175757929823926201933177939198474670477114758543949574471402216297821332812807680748108014048332883825459046239499867523999853830321 := rfl
  have hBridge31 : (q11EdgeS000G035082P00LogY * q11EdgeS000G035082P00LogP6) = N3.frac (2588830590923016694056946811060005116435797509078691592865652740006643015515317160813615958062863693662036729617079106727675230605435971901) (1149449177547698631324462257894389266682545213582772135752266376123634721545233923350839988377149267474653526070911977908824244825874260157775383434340669) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (594133210189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (594133210189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (352994271449486453415721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (44377396301 : Int) * (44377396301 : Int) * (352994271449486453415721 : Int) = (1969353302456008482601 : Int) * 594133210189 * 594133210189 := rfl
  have hBridge36 : (q11EdgeS000G035082P00LogY * q11EdgeS000G035082P00LogY) = N3.frac (1969353302456008482601) (352994271449486453415721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G035082P00LogY ^ 2) = (q11EdgeS000G035082P00LogY * q11EdgeS000G035082P00LogY) := pow_two q11EdgeS000G035082P00LogY
  have hBridge38 : (q11EdgeS000G035082P00LogY ^ 2) = N3.frac (1969353302456008482601) (352994271449486453415721) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (352994271449486453415721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (352994271449486453415721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 352994271449486453415721 - (1969353302456008482601 : Int) * 1) * (352994271449486453415721 : Int) = (351024918147030444933120 : Int) * 1 * 352994271449486453415721 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G035082P00LogY ^ 2)) = N3.frac (351024918147030444933120) (352994271449486453415721) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1149449177547698631324462257894389266682545213582772135752266376123634721545233923350839988377149267474653526070911977908824244825874260157775383434340669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (352994271449486453415721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1143036406245451492848475425318809098336835043479370795187098155627207453776385178436898468657833329955449007378521387588275278757875569898809271705927680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (351024918147030444933120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (2588830590923016694056946811060005116435797509078691592865652740006643015515317160813615958062863693662036729617079106727675230605435971901 : Int) * 352994271449486453415721 * (1143036406245451492848475425318809098336835043479370795187098155627207453776385178436898468657833329955449007378521387588275278757875569898809271705927680 : Int) = (2588830590923016694056946811060005116435797509078691592865652740006643015515317160813615958062863693662036729617079106727675230605435971901 : Int) * 1149449177547698631324462257894389266682545213582772135752266376123634721545233923350839988377149267474653526070911977908824244825874260157775383434340669 * (351024918147030444933120 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G035082P00LogY * q11EdgeS000G035082P00LogP6) / ((1 : Rat) - (q11EdgeS000G035082P00LogY ^ 2))) = N3.frac (2588830590923016694056946811060005116435797509078691592865652740006643015515317160813615958062863693662036729617079106727675230605435971901) (1143036406245451492848475425318809098336835043479370795187098155627207453776385178436898468657833329955449007378521387588275278757875569898809271705927680) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1143036406245451492848475425318809098336835043479370795187098155627207453776385178436898468657833329955449007378521387588275278757875569898809271705927680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (571518203122725746424237712659404549168417521739685397593549077813603726888192589218449234328916664977724503689260693794137639378937784949404635852963840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (2588830590923016694056946811060005116435797509078691592865652740006643015515317160813615958062863693662036729617079106727675230605435971901 : Int) * (571518203122725746424237712659404549168417521739685397593549077813603726888192589218449234328916664977724503689260693794137639378937784949404635852963840 : Int) = (2588830590923016694056946811060005116435797509078691592865652740006643015515317160813615958062863693662036729617079106727675230605435971901 : Int) * 1 * 1143036406245451492848475425318809098336835043479370795187098155627207453776385178436898468657833329955449007378521387588275278757875569898809271705927680 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G035082P00LogY * q11EdgeS000G035082P00LogP6) / ((1 : Rat) - (q11EdgeS000G035082P00LogY ^ 2)))) = N3.frac (2588830590923016694056946811060005116435797509078691592865652740006643015515317160813615958062863693662036729617079106727675230605435971901) (571518203122725746424237712659404549168417521739685397593549077813603726888192589218449234328916664977724503689260693794137639378937784949404635852963840) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G035082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G035082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G035082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G035082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1277021212981 : Int) * 274877906944 - (319255303245 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS000G035082P00LogUp - q11EdgeS000G035082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1277021212980 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (319255303245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1277021212980 : Int) = (1 : Int) * 1099511627776 * (319255303245 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G035082P00LogUp - q11EdgeS000G035082P00LogDown) / q11EdgeS000G035082P00LogDown) = N3.frac (1) (1277021212980) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1611859990106189548186969123220002994975932073946380885699671714978036900069216103286429584451571517930428027419560220688985812986555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (571518203122725746424237712659404549168417521739685397593549077813603726888192589218449234328916664977724503689260693794137639378937784949404635852963840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (18860100703049949631999844517760350122557778217409618120587119567848922987310355444208824732854249944264908621745602895206542099504946903330352983147806720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((241237545759445354696632535060384053310016342736288176380336256551296101436787219304896790769131613838552273192063509787910774360968 : Int) * 571518203122725746424237712659404549168417521739685397593549077813603726888192589218449234328916664977724503689260693794137639378937784949404635852963840 - (2588830590923016694056946811060005116435797509078691592865652740006643015515317160813615958062863693662036729617079106727675230605435971901 : Int) * 1611859990106189548186969123220002994975932073946380885699671714978036900069216103286429584451571517930428027419560220688985812986555) * (18860100703049949631999844517760350122557778217409618120587119567848922987310355444208824732854249944264908621745602895206542099504946903330352983147806720 : Int) = (2822679658473241803438882770100444576453625038894570721438605286096837187280321718207644459160920426594427026017064763579984944478426781403931456662875939 : Int) * 1611859990106189548186969123220002994975932073946380885699671714978036900069216103286429584451571517930428027419560220688985812986555 * 571518203122725746424237712659404549168417521739685397593549077813603726888192589218449234328916664977724503689260693794137639378937784949404635852963840 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G035082P00LogY * q11EdgeS000G035082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G035082P00LogY * q11EdgeS000G035082P00LogP6) / ((1 : Rat) - (q11EdgeS000G035082P00LogY ^ 2))))) = N3.frac (2822679658473241803438882770100444576453625038894570721438605286096837187280321718207644459160920426594427026017064763579984944478426781403931456662875939) (18860100703049949631999844517760350122557778217409618120587119567848922987310355444208824732854249944264908621745602895206542099504946903330352983147806720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G035082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (18860100703049949631999844517760350122557778217409618120587119567848922987310355444208824732854249944264908621745602895206542099504946903330352983147806720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1798639364533419573974594547058138859039094754925691425379478413376705454569850487156755898747849459101191389250335969467786989164824190457377718272000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2822679658473241803438882770100444576453625038894570721438605286096837187280321718207644459160920426594427026017064763579984944478426781403931456662875939 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 18860100703049949631999844517760350122557778217409618120587119567848922987310355444208824732854249944264908621745602895206542099504946903330352983147806720) * (1798639364533419573974594547058138859039094754925691425379478413376705454569850487156755898747849459101191389250335969467786989164824190457377718272000000000000000000000 : Int) = (2762635318113772547166300707868707106491775756671916591890078703039108831873979573687461351030044128223340501353083223117983870292279238667500839865188257135310596556723 : Int) * 18860100703049949631999844517760350122557778217409618120587119567848922987310355444208824732854249944264908621745602895206542099504946903330352983147806720 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G035082P00LogY * q11EdgeS000G035082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G035082P00LogY * q11EdgeS000G035082P00LogP6) / ((1 : Rat) - (q11EdgeS000G035082P00LogY ^ 2))))) + ((q11EdgeS000G035082P00LogK : Rat) * L2.lo)) = N3.frac (2762635318113772547166300707868707106491775756671916591890078703039108831873979573687461351030044128223340501353083223117983870292279238667500839865188257135310596556723) (1798639364533419573974594547058138859039094754925691425379478413376705454569850487156755898747849459101191389250335969467786989164824190457377718272000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1611859990106189548186969123220002994975932073946380885699671714978036900069216103286429584451571517930428027419560220688985812986555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (571518203122725746424237712659404549168417521739685397593549077813603726888192589218449234328916664977724503689260693794137639378937784949404635852963840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3772020140609989926399968903552070024511555643481923624117423913569784597462071088841764946570849988852981724349120579041308419900989380666070596629561344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((241237545759445354696632535060384053310016342736288176380336256551296101436787219304896790769131613838552273192063509787910774360968 : Int) * 571518203122725746424237712659404549168417521739685397593549077813603726888192589218449234328916664977724503689260693794137639378937784949404635852963840 + (2588830590923016694056946811060005116435797509078691592865652740006643015515317160813615958062863693662036729617079106727675230605435971901 : Int) * 1611859990106189548186969123220002994975932073946380885699671714978036900069216103286429584451571517930428027419560220688985812986555) * (3772020140609989926399968903552070024511555643481923624117423913569784597462071088841764946570849988852981724349120579041308419900989380666070596629561344 : Int) = (564535931694682533251576737840450466988630999846451096814840895948393264072232431329333694018706825049531835004169291600827934339894161593830283087404281 : Int) * 1611859990106189548186969123220002994975932073946380885699671714978036900069216103286429584451571517930428027419560220688985812986555 * 571518203122725746424237712659404549168417521739685397593549077813603726888192589218449234328916664977724503689260693794137639378937784949404635852963840 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G035082P00LogY * q11EdgeS000G035082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G035082P00LogY * q11EdgeS000G035082P00LogP6) / ((1 : Rat) - (q11EdgeS000G035082P00LogY ^ 2))))) = N3.frac (564535931694682533251576737840450466988630999846451096814840895948393264072232431329333694018706825049531835004169291600827934339894161593830283087404281) (3772020140609989926399968903552070024511555643481923624117423913569784597462071088841764946570849988852981724349120579041308419900989380666070596629561344) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (3772020140609989926399968903552070024511555643481923624117423913569784597462071088841764946570849988852981724349120579041308419900989380666070596629561344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1277021212980 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (18860100703049949631999844517760350122557778217409618120587119567848922987310355444208824732854249944264908621745602895206542099504946903330352983147806720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((564535931694682533251576737840450466988630999846451096814840895948393264072232431329333694018706825049531835004169291600827934339894161593830283087404281 : Int) * 1277021212980 + (1 : Int) * 3772020140609989926399968903552070024511555643481923624117423913569784597462071088841764946570849988852981724349120579041308419900989380666070596629561344) * (18860100703049949631999844517760350122557778217409618120587119567848922987310355444208824732854249944264908621745602895206542099504946903330352983147806720 : Int) = (2822679658488181489603455886912417771695350640995335335945601086806797475761198213914035943800140574710755430520187825430377116859069179498079897170792669 : Int) * 3772020140609989926399968903552070024511555643481923624117423913569784597462071088841764946570849988852981724349120579041308419900989380666070596629561344 * 1277021212980 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G035082P00LogY * q11EdgeS000G035082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G035082P00LogY * q11EdgeS000G035082P00LogP6) / ((1 : Rat) - (q11EdgeS000G035082P00LogY ^ 2))))) + ((q11EdgeS000G035082P00LogUp - q11EdgeS000G035082P00LogDown) / q11EdgeS000G035082P00LogDown)) = N3.frac (2822679658488181489603455886912417771695350640995335335945601086806797475761198213914035943800140574710755430520187825430377116859069179498079897170792669) (18860100703049949631999844517760350122557778217409618120587119567848922987310355444208824732854249944264908621745602895206542099504946903330352983147806720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G035082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (18860100703049949631999844517760350122557778217409618120587119567848922987310355444208824732854249944264908621745602895206542099504946903330352983147806720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1798639364533419573974594547058138859039094754925691425379478413376705454569850487156755898747849459101191389250335969467786989164824190457377718272000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2822679658488181489603455886912417771695350640995335335945601086806797475761198213914035943800140574710755430520187825430377116859069179498079897170792669 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 18860100703049949631999844517760350122557778217409618120587119567848922987310355444208824732854249944264908621745602895206542099504946903330352983147806720) * (1798639364533419573974594547058138859039094754925691425379478413376705454569850487156755898747849459101191389250335969467786989164824190457377718272000000000000000000000 : Int) = (2762635318115197306668930304408974392268460068647041457875196744759001288378996924346077353171409261413948149627393484056525472391138415673703683026478103918630137149517 : Int) * 18860100703049949631999844517760350122557778217409618120587119567848922987310355444208824732854249944264908621745602895206542099504946903330352983147806720 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G035082P00LogY * q11EdgeS000G035082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G035082P00LogY * q11EdgeS000G035082P00LogP6) / ((1 : Rat) - (q11EdgeS000G035082P00LogY ^ 2))))) + ((q11EdgeS000G035082P00LogUp - q11EdgeS000G035082P00LogDown) / q11EdgeS000G035082P00LogDown)) + ((q11EdgeS000G035082P00LogK : Rat) * L2.hi)) = N3.frac (2762635318115197306668930304408974392268460068647041457875196744759001288378996924346077353171409261413948149627393484056525472391138415673703683026478103918630137149517) (1798639364533419573974594547058138859039094754925691425379478413376705454569850487156755898747849459101191389250335969467786989164824190457377718272000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1798639364533419573974594547058138859039094754925691425379478413376705454569850487156755898747849459101191389250335969467786989164824190457377718272000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1688804168009 : Int) * 1798639364533419573974594547058138859039094754925691425379478413376705454569850487156755898747849459101191389250335969467786989164824190457377718272000000000000000000000 ≤ (2762635318113772547166300707868707106491775756671916591890078703039108831873979573687461351030044128223340501353083223117983870292279238667500839865188257135310596556723 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1643525197160654133394807959840392178315042077707366238259038415888694625786683203767003048587780455447962026078606561440379858305114987820495839077800707424126446338048 rfl
  have hInt114 : (2762635318113772547166300707868707106491775756671916591890078703039108831873979573687461351030044128223340501353083223117983870292279238667500839865188257135310596556723 : Int) * 1099511627776 < ((1688804168009 : Int)+1) * 1798639364533419573974594547058138859039094754925691425379478413376705454569850487156755898747849459101191389250335969467786989164824190457377718272000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 155114167372765440579786587217746680724052677218325187120439997488010828783167283389752850160069003653229363171729408027407130859709202636881879194199292575873553661951 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G035082P00LogY * q11EdgeS000G035082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G035082P00LogY * q11EdgeS000G035082P00LogP6) / ((1 : Rat) - (q11EdgeS000G035082P00LogY ^ 2))))) + ((q11EdgeS000G035082P00LogK : Rat) * L2.lo))) = N3.frac (1688804168009) 1099511627776 := root129_rdn_cert (1688804168009 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1798639364533419573974594547058138859039094754925691425379478413376705454569850487156755898747849459101191389250335969467786989164824190457377718272000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1688804168011 : Int)-1) * 1798639364533419573974594547058138859039094754925691425379478413376705454569850487156755898747849459101191389250335969467786989164824190457377718272000000000000000000000 < (2762635318115197306668930304408974392268460068647041457875196744759001288378996924346077353171409261413948149627393484056525472391138415673703683026478103918630137149517 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1411425472552826403803634727225793607128098342932666655823993494006896304994698910384126407015990824988923005023457011184144651826089330472147269275106349355565362184191 rfl
  have hInt118 : (2762635318115197306668930304408974392268460068647041457875196744759001288378996924346077353171409261413948149627393484056525472391138415673703683026478103918630137149517 : Int) * 1099511627776 ≤ (1688804168011 : Int) * 1798639364533419573974594547058138859039094754925691425379478413376705454569850487156755898747849459101191389250335969467786989164824190457377718272000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 387213891980593170170959819832345251910996411993024769555484919369809149575151576772629491731858634112268384226878958283642337338734859985230448996893650644434637815808 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G035082P00LogY * q11EdgeS000G035082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G035082P00LogY * q11EdgeS000G035082P00LogP6) / ((1 : Rat) - (q11EdgeS000G035082P00LogY ^ 2))))) + ((q11EdgeS000G035082P00LogUp - q11EdgeS000G035082P00LogDown) / q11EdgeS000G035082P00LogDown)) + ((q11EdgeS000G035082P00LogK : Rat) * L2.hi))) = N3.frac (1688804168011) 1099511627776 := root129_rup_cert (1688804168011 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G035082P00LogPositive.lo = N3.frac (1688804168009) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G035082P00LogPositive.hi = N3.frac (1688804168011) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1688804168009 : Int) * 1099511627776 = (1688804168009 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G035082P00LogY * q11EdgeS000G035082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G035082P00LogY * q11EdgeS000G035082P00LogP6) / ((1 : Rat) - (q11EdgeS000G035082P00LogY ^ 2))))) + ((q11EdgeS000G035082P00LogK : Rat) * L2.lo))) = q11EdgeS000G035082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1688804168011 : Int) * 1099511627776 = (1688804168011 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G035082P00LogY * q11EdgeS000G035082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G035082P00LogY * q11EdgeS000G035082P00LogP6) / ((1 : Rat) - (q11EdgeS000G035082P00LogY ^ 2))))) + ((q11EdgeS000G035082P00LogUp - q11EdgeS000G035082P00LogDown) / q11EdgeS000G035082P00LogDown)) + ((q11EdgeS000G035082P00LogK : Rat) * L2.hi))) = q11EdgeS000G035082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G035082P00LogValue : QI := ⟨((1688804168009 : Rat) / 1099511627776), ((1688804168011 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G035082P00LogValue_exact : logI q11EdgeS000G035082P00LogArgument = q11EdgeS000G035082P00LogValue := by
  refine q11LogI082_exact q11EdgeS000G035082P00LogArgument q11EdgeS000G035082P00LogK q11EdgeS000G035082P00LogPositive q11EdgeS000G035082P00LogValue q11EdgeS000G035082P00LogK_exact q11EdgeS000G035082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082P00LogArgument = N3.frac (11631676434622580767504119543928800164641) (2503710071609286086054795840016025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2503710071609286086054795840016025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2503710071609286086054795840016024999999 rfl
  have hInt7 : (0 : Int) * 2503710071609286086054795840016025000000 < (11631676434622580767504119543928800164641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11631676434622580767504119543928800164640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G035082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G035082P00LogPositive.lo = N3.frac (1688804168009) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G035082P00LogPositive.hi = N3.frac (1688804168011) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G035082P00LogValue.lo = N3.frac (1688804168009) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G035082P00LogValue.hi = N3.frac (1688804168011) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1688804168009 : Int) * 1099511627776 = (1688804168009 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G035082P00LogPositive.lo = q11EdgeS000G035082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1688804168011 : Int) * 1099511627776 = (1688804168011 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G035082P00LogPositive.hi = q11EdgeS000G035082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G035082P00AtanMagnitude : Rat := ((107805157797941424879 : Rat) / 3118394905000000000)
def q11EdgeS000G035082P00AtanReduced : Rat := ((3118394905000000000 : Rat) / 107805157797941424879)
def q11EdgeS000G035082P00AtanRatio : Rat := ((3118394905000000000 : Rat) / 107805157797941424879)
def q11EdgeS000G035082P00AtanDown : Rat := ((31804707011 : Rat) / 1099511627776)
def q11EdgeS000G035082P00AtanUp : Rat := ((7951176753 : Rat) / 274877906944)
def q11EdgeS000G035082P00AtanIndex : Nat := 0
theorem q11EdgeS000G035082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G035082P00AtanArgument = q11EdgeS000G035082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G035082P00AtanArgument = N3.frac (107805157797941424879) (3118394905000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3118394905000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3118394904999999999 rfl
  have hInt5 : (0 : Int) * 3118394905000000000 ≤ (107805157797941424879 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 107805157797941424879 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G035082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G035082P00AtanMagnitude = N3.frac (107805157797941424879) (3118394905000000000) := rfl
  have hInt8 : (3118394905000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3118394905000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (107805157797941424879 : Int) * 3118394905000000000 = (107805157797941424879 : Int) * 3118394905000000000 := rfl
  have hBridge11 : q11EdgeS000G035082P00AtanArgument = q11EdgeS000G035082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G035082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G035082P00AtanMagnitude = q11EdgeS000G035082P00AtanReduced := by
  have hBridge1 : q11EdgeS000G035082P00AtanMagnitude = N3.frac (107805157797941424879) (3118394905000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3118394905000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3118394904999999999 rfl
  have hInt5 : (1 : Int) * 3118394905000000000 < (107805157797941424879 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104686762892941424878 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G035082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3118394905000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (107805157797941424879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (107805157797941424879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3118394905000000000 * (107805157797941424879 : Int) = (3118394905000000000 : Int) * 1 * (107805157797941424879 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G035082P00AtanMagnitude) = N3.frac (3118394905000000000) (107805157797941424879) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G035082P00AtanReduced = N3.frac (3118394905000000000) (107805157797941424879) := rfl
  have hInt14 : (107805157797941424879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (107805157797941424879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3118394905000000000 : Int) * 107805157797941424879 = (3118394905000000000 : Int) * 107805157797941424879 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G035082P00AtanMagnitude) = q11EdgeS000G035082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G035082P00AtanIndex_exact : atIdx q11EdgeS000G035082P00AtanReduced = q11EdgeS000G035082P00AtanIndex := by
  have hBridge1 : q11EdgeS000G035082P00AtanReduced = N3.frac (3118394905000000000) (107805157797941424879) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (107805157797941424879 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 107805157797941424878 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3118394905000000000 : Int) * 8 < (1 : Int) * 107805157797941424879 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82857998557941424878 rfl
  have hBridge13 : q11EdgeS000G035082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G035082P00AtanIndex]
theorem q11EdgeS000G035082P00AtanRatio_exact : (q11EdgeS000G035082P00AtanReduced - (q11EdgeS000G035082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G035082P00AtanReduced * ((q11EdgeS000G035082P00AtanIndex : Rat) / 4)) = q11EdgeS000G035082P00AtanRatio := by
  have hBridge1 : q11EdgeS000G035082P00AtanReduced = N3.frac (3118394905000000000) (107805157797941424879) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G035082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G035082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G035082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G035082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (107805157797941424879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (107805157797941424879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3118394905000000000 : Int) * 1 - (0 : Int) * 107805157797941424879) * (107805157797941424879 : Int) = (3118394905000000000 : Int) * 107805157797941424879 * 1 := rfl
  have hBridge16 : (q11EdgeS000G035082P00AtanReduced - ((q11EdgeS000G035082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (3118394905000000000) (107805157797941424879) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (107805157797941424879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3118394905000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 107805157797941424879 * 1 := rfl
  have hBridge22 : (q11EdgeS000G035082P00AtanReduced * ((q11EdgeS000G035082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G035082P00AtanReduced * ((q11EdgeS000G035082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (107805157797941424879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (107805157797941424879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3118394905000000000 : Int) * 1 * (107805157797941424879 : Int) = (3118394905000000000 : Int) * 107805157797941424879 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G035082P00AtanReduced - ((q11EdgeS000G035082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G035082P00AtanReduced * ((q11EdgeS000G035082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3118394905000000000) (107805157797941424879) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G035082P00AtanRatio = N3.frac (3118394905000000000) (107805157797941424879) := rfl
  have hInt35 : (107805157797941424879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (107805157797941424879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3118394905000000000 : Int) * 107805157797941424879 = (3118394905000000000 : Int) * 107805157797941424879 := rfl
  have hBridge38 : ((q11EdgeS000G035082P00AtanReduced - ((q11EdgeS000G035082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G035082P00AtanReduced * ((q11EdgeS000G035082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G035082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G035082P00AtanDown_exact : rdn q11EdgeS000G035082P00AtanRatio = q11EdgeS000G035082P00AtanDown := by
  have hBridge1 : q11EdgeS000G035082P00AtanRatio = N3.frac (3118394905000000000) (107805157797941424879) := rfl
  have hInt2 : 0 < (107805157797941424879 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (31804707011 : Int) * 107805157797941424879 ≤ (3118394905000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6785924063538873331 rfl
  have hInt4 : (3118394905000000000 : Int) * 1099511627776 < ((31804707011 : Int)+1) * 107805157797941424879 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101019233734402551547 rfl
  have hBridge5 : (rdn q11EdgeS000G035082P00AtanRatio) = N3.frac (31804707011) 1099511627776 := root129_rdn_cert (31804707011 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G035082P00AtanDown = N3.frac (31804707011) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (31804707011 : Int) * 1099511627776 = (31804707011 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G035082P00AtanRatio) = q11EdgeS000G035082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G035082P00AtanUp_exact : rup q11EdgeS000G035082P00AtanRatio = q11EdgeS000G035082P00AtanUp := by
  have hBridge1 : q11EdgeS000G035082P00AtanRatio = N3.frac (3118394905000000000) (107805157797941424879) := rfl
  have hInt2 : 0 < (107805157797941424879 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((31804707012 : Int)-1) * 107805157797941424879 < (3118394905000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6785924063538873330 rfl
  have hInt4 : (3118394905000000000 : Int) * 1099511627776 ≤ (31804707012 : Int) * 107805157797941424879 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 101019233734402551548 rfl
  have hBridge5 : (rup q11EdgeS000G035082P00AtanRatio) = N3.frac (31804707012) 1099511627776 := root129_rup_cert (31804707012 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G035082P00AtanUp = N3.frac (7951176753) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (31804707012 : Int) * 274877906944 = (7951176753 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G035082P00AtanRatio) = q11EdgeS000G035082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G035082P00AtanH0 : Rat := ((116168851249635688115611617273862992306384736933513108407536369372263346263957281842068286074940587866335663256181801277249 : Rat) / (45 * 2 ^ 400))
def q11EdgeS000G035082P00AtanH1 : Rat := ((32023730027425703080225094594014323720756011293159013828636368189572087663571860909081367795724551 : Rat) / (45 * 2 ^ 320))
def q11EdgeS000G035082P00AtanH2 : Rat := ((15892125979245909020075835193629052608318389803874010890099558036953697009 : Rat) / (45 * 2 ^ 240))
def q11EdgeS000G035082P00AtanH3 : Rat := ((13144960463605484946085351376193559089703070155565 : Rat) / (63 * 2 ^ 160))
def q11EdgeS000G035082P00AtanH4 : Rat := ((1208098196478947358980077 : Rat) / (9 * 2 ^ 80))
def q11EdgeS000G035082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G035082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G035082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G035082P00AtanP1 : Rat := ((1011539388055552554121 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G035082P00AtanP2 : Rat := ((1023211933587801737197872522165366634082641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G035082P00AtanP3 : Rat := ((1035019173152543649828362219684274032009224920615391517339113561 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G035082P00AtanP4 : Rat := ((1046962661036487992823497176037657072132706111249429072603346785849026084007617534881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G035082P00AtanP5 : Rat := ((1059043969461861959819924402645953886171312003390797956589968329995639166099711447038569258510745357794601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G035082P00AtanP6 : Rat := ((1071264688793375133606775678227081252486068555930183773386611370460011309003091196582730288793666494555216746593122081254100721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G035082P00AtanH6_exact : hsum (-q11EdgeS000G035082P00AtanDown ^ 2) 6 0 = q11EdgeS000G035082P00AtanH6 := by
  have hBridge1 : q11EdgeS000G035082P00AtanDown = N3.frac (31804707011) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31804707011 : Int) * (31804707011 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1011539388055552554121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082P00AtanDown * q11EdgeS000G035082P00AtanDown) = N3.frac (1011539388055552554121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P00AtanDown ^ 2) = (q11EdgeS000G035082P00AtanDown * q11EdgeS000G035082P00AtanDown) := pow_two q11EdgeS000G035082P00AtanDown
  have hBridge8 : (q11EdgeS000G035082P00AtanDown ^ 2) = N3.frac (1011539388055552554121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082P00AtanDown ^ 2)) = N3.frac (-1011539388055552554121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1011539388055552554121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G035082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G035082P00AtanH5_exact : hsum (-q11EdgeS000G035082P00AtanDown ^ 2) 5 1 = q11EdgeS000G035082P00AtanH5 := by
  have hBridge1 : q11EdgeS000G035082P00AtanDown = N3.frac (31804707011) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31804707011 : Int) * (31804707011 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1011539388055552554121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082P00AtanDown * q11EdgeS000G035082P00AtanDown) = N3.frac (1011539388055552554121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P00AtanDown ^ 2) = (q11EdgeS000G035082P00AtanDown * q11EdgeS000G035082P00AtanDown) := pow_two q11EdgeS000G035082P00AtanDown
  have hBridge8 : (q11EdgeS000G035082P00AtanDown ^ 2) = N3.frac (1011539388055552554121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082P00AtanDown ^ 2)) = N3.frac (-1011539388055552554121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1011539388055552554121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1011539388055552554121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G035082P00AtanDown ^ 2)) * q11EdgeS000G035082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G035082P00AtanDown ^ 2)) * q11EdgeS000G035082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G035082P00AtanDown ^ 2)) * q11EdgeS000G035082P00AtanH6)) = q11EdgeS000G035082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082P00AtanDown ^ 2) 5 0 q11EdgeS000G035082P00AtanH6 q11EdgeS000G035082P00AtanH5 q11EdgeS000G035082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4b95655bf2e9d745 : q11EdgeS000G035082P00AtanH4 = N3.frac (1208098196478947358980077) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G035082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P00AtanH4_exact : hsum (-q11EdgeS000G035082P00AtanDown ^ 2) 4 2 = q11EdgeS000G035082P00AtanH4 := by
  have hBridge1 : q11EdgeS000G035082P00AtanDown = N3.frac (31804707011) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31804707011 : Int) * (31804707011 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1011539388055552554121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082P00AtanDown * q11EdgeS000G035082P00AtanDown) = N3.frac (1011539388055552554121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P00AtanDown ^ 2) = (q11EdgeS000G035082P00AtanDown * q11EdgeS000G035082P00AtanDown) := pow_two q11EdgeS000G035082P00AtanDown
  have hBridge8 : (q11EdgeS000G035082P00AtanDown ^ 2) = N3.frac (1011539388055552554121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082P00AtanDown ^ 2)) = N3.frac (-1011539388055552554121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1011539388055552554121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082P00AtanH4 = N3.frac (1208098196478947358980077) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4b95655bf2e9d745
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-1011539388055552554121 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-91958126186868414011 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G035082P00AtanDown ^ 2)) * q11EdgeS000G035082P00AtanH5) = N3.frac (-91958126186868414011) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-91958126186868414011 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1208098196478947358980077 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G035082P00AtanDown ^ 2)) * q11EdgeS000G035082P00AtanH5)) = N3.frac (1208098196478947358980077) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1208098196478947358980077 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1208098196478947358980077 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G035082P00AtanDown ^ 2)) * q11EdgeS000G035082P00AtanH5)) = q11EdgeS000G035082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082P00AtanDown ^ 2) 4 1 q11EdgeS000G035082P00AtanH5 q11EdgeS000G035082P00AtanH4 q11EdgeS000G035082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a7a5475c5548f4e2 : q11EdgeS000G035082P00AtanH3 = N3.frac (13144960463605484946085351376193559089703070155565) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G035082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P00AtanH3_exact : hsum (-q11EdgeS000G035082P00AtanDown ^ 2) 3 3 = q11EdgeS000G035082P00AtanH3 := by
  have hBridge1 : q11EdgeS000G035082P00AtanDown = N3.frac (31804707011) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31804707011 : Int) * (31804707011 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1011539388055552554121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082P00AtanDown * q11EdgeS000G035082P00AtanDown) = N3.frac (1011539388055552554121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P00AtanDown ^ 2) = (q11EdgeS000G035082P00AtanDown * q11EdgeS000G035082P00AtanDown) := pow_two q11EdgeS000G035082P00AtanDown
  have hBridge8 : (q11EdgeS000G035082P00AtanDown ^ 2) = N3.frac (1011539388055552554121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082P00AtanDown ^ 2)) = N3.frac (-1011539388055552554121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1011539388055552554121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082P00AtanH3 = N3.frac (13144960463605484946085351376193559089703070155565) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a7a5475c5548f4e2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082P00AtanH4 = N3.frac (1208098196478947358980077) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4b95655bf2e9d745
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-1011539388055552554121 : Int) * (1208098196478947358980077 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-1222038910377331106830302607569726742903247317 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G035082P00AtanDown ^ 2)) * q11EdgeS000G035082P00AtanH4) = N3.frac (-1222038910377331106830302607569726742903247317) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-1222038910377331106830302607569726742903247317 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13144960463605484946085351376193559089703070155565 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G035082P00AtanDown ^ 2)) * q11EdgeS000G035082P00AtanH4)) = N3.frac (13144960463605484946085351376193559089703070155565) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13144960463605484946085351376193559089703070155565 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13144960463605484946085351376193559089703070155565 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G035082P00AtanDown ^ 2)) * q11EdgeS000G035082P00AtanH4)) = q11EdgeS000G035082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082P00AtanDown ^ 2) 3 2 q11EdgeS000G035082P00AtanH4 q11EdgeS000G035082P00AtanH3 q11EdgeS000G035082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e7b2842a72ec5116 : q11EdgeS000G035082P00AtanH2 = N3.frac (15892125979245909020075835193629052608318389803874010890099558036953697009) (((45 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G035082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P00AtanH2_exact : hsum (-q11EdgeS000G035082P00AtanDown ^ 2) 2 4 = q11EdgeS000G035082P00AtanH2 := by
  have hBridge1 : q11EdgeS000G035082P00AtanDown = N3.frac (31804707011) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31804707011 : Int) * (31804707011 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1011539388055552554121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082P00AtanDown * q11EdgeS000G035082P00AtanDown) = N3.frac (1011539388055552554121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P00AtanDown ^ 2) = (q11EdgeS000G035082P00AtanDown * q11EdgeS000G035082P00AtanDown) := pow_two q11EdgeS000G035082P00AtanDown
  have hBridge8 : (q11EdgeS000G035082P00AtanDown ^ 2) = N3.frac (1011539388055552554121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082P00AtanDown ^ 2)) = N3.frac (-1011539388055552554121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1011539388055552554121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082P00AtanH2 = N3.frac (15892125979245909020075835193629052608318389803874010890099558036953697009) (((45 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e7b2842a72ec5116
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082P00AtanH3 = N3.frac (13144960463605484946085351376193559089703070155565) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a7a5475c5548f4e2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((9 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-1011539388055552554121 : Int) * (13144960463605484946085351376193559089703070155565 : Int) * (((9 * 2 ^ 240 : Nat) : Int) : Int) = (-1899520751909989234768462611442806825793053601311946598979554935976195 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G035082P00AtanDown ^ 2)) * q11EdgeS000G035082P00AtanH3) = N3.frac (-1899520751909989234768462611442806825793053601311946598979554935976195) (((9 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 240 : Nat) : Int) + (-1899520751909989234768462611442806825793053601311946598979554935976195 : Int) * 5) * (((45 * 2 ^ 240 : Nat) : Int) : Int) = (15892125979245909020075835193629052608318389803874010890099558036953697009 : Int) * 5 * ((9 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G035082P00AtanDown ^ 2)) * q11EdgeS000G035082P00AtanH3)) = N3.frac (15892125979245909020075835193629052608318389803874010890099558036953697009) (((45 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (15892125979245909020075835193629052608318389803874010890099558036953697009 : Int) * ((45 * 2 ^ 240 : Nat) : Int) = (15892125979245909020075835193629052608318389803874010890099558036953697009 : Int) * ((45 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G035082P00AtanDown ^ 2)) * q11EdgeS000G035082P00AtanH3)) = q11EdgeS000G035082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082P00AtanDown ^ 2) 2 3 q11EdgeS000G035082P00AtanH3 q11EdgeS000G035082P00AtanH2 q11EdgeS000G035082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_dd510b81e49603d7 : q11EdgeS000G035082P00AtanH1 = N3.frac (32023730027425703080225094594014323720756011293159013828636368189572087663571860909081367795724551) (((45 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G035082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P00AtanH1_exact : hsum (-q11EdgeS000G035082P00AtanDown ^ 2) 1 5 = q11EdgeS000G035082P00AtanH1 := by
  have hBridge1 : q11EdgeS000G035082P00AtanDown = N3.frac (31804707011) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31804707011 : Int) * (31804707011 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1011539388055552554121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082P00AtanDown * q11EdgeS000G035082P00AtanDown) = N3.frac (1011539388055552554121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P00AtanDown ^ 2) = (q11EdgeS000G035082P00AtanDown * q11EdgeS000G035082P00AtanDown) := pow_two q11EdgeS000G035082P00AtanDown
  have hBridge8 : (q11EdgeS000G035082P00AtanDown ^ 2) = N3.frac (1011539388055552554121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082P00AtanDown ^ 2)) = N3.frac (-1011539388055552554121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1011539388055552554121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082P00AtanH1 = N3.frac (32023730027425703080225094594014323720756011293159013828636368189572087663571860909081367795724551) (((45 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_dd510b81e49603d7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082P00AtanH2 = N3.frac (15892125979245909020075835193629052608318389803874010890099558036953697009) (((45 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e7b2842a72ec5116
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt22 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt23 : (-1011539388055552554121 : Int) * (15892125979245909020075835193629052608318389803874010890099558036953697009 : Int) * (((45 * 2 ^ 320 : Nat) : Int) : Int) = (-16075511387948155700230998528957998284556542190777720569255927761208223137747341263063508324089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((45 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G035082P00AtanDown ^ 2)) * q11EdgeS000G035082P00AtanH2) = N3.frac (-16075511387948155700230998528957998284556542190777720569255927761208223137747341263063508324089) (((45 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt27 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((45 * 2 ^ 320 : Nat) : Int) + (-16075511387948155700230998528957998284556542190777720569255927761208223137747341263063508324089 : Int) * 3) * (((45 * 2 ^ 320 : Nat) : Int) : Int) = (32023730027425703080225094594014323720756011293159013828636368189572087663571860909081367795724551 : Int) * 3 * ((45 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G035082P00AtanDown ^ 2)) * q11EdgeS000G035082P00AtanH2)) = N3.frac (32023730027425703080225094594014323720756011293159013828636368189572087663571860909081367795724551) (((45 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (32023730027425703080225094594014323720756011293159013828636368189572087663571860909081367795724551 : Int) * ((45 * 2 ^ 320 : Nat) : Int) = (32023730027425703080225094594014323720756011293159013828636368189572087663571860909081367795724551 : Int) * ((45 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G035082P00AtanDown ^ 2)) * q11EdgeS000G035082P00AtanH2)) = q11EdgeS000G035082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082P00AtanDown ^ 2) 1 4 q11EdgeS000G035082P00AtanH2 q11EdgeS000G035082P00AtanH1 q11EdgeS000G035082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a283a0c30fa3dffa : q11EdgeS000G035082P00AtanH0 = N3.frac (116168851249635688115611617273862992306384736933513108407536369372263346263957281842068286074940587866335663256181801277249) (((45 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G035082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P00AtanH0_exact : hsum (-q11EdgeS000G035082P00AtanDown ^ 2) 0 6 = q11EdgeS000G035082P00AtanH0 := by
  have hBridge1 : q11EdgeS000G035082P00AtanDown = N3.frac (31804707011) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31804707011 : Int) * (31804707011 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1011539388055552554121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082P00AtanDown * q11EdgeS000G035082P00AtanDown) = N3.frac (1011539388055552554121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P00AtanDown ^ 2) = (q11EdgeS000G035082P00AtanDown * q11EdgeS000G035082P00AtanDown) := pow_two q11EdgeS000G035082P00AtanDown
  have hBridge8 : (q11EdgeS000G035082P00AtanDown ^ 2) = N3.frac (1011539388055552554121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082P00AtanDown ^ 2)) = N3.frac (-1011539388055552554121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1011539388055552554121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082P00AtanH0 = N3.frac (116168851249635688115611617273862992306384736933513108407536369372263346263957281842068286074940587866335663256181801277249) (((45 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a283a0c30fa3dffa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082P00AtanH1 = N3.frac (32023730027425703080225094594014323720756011293159013828636368189572087663571860909081367795724551) (((45 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_dd510b81e49603d7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt22 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt23 : (-1011539388055552554121 : Int) * (32023730027425703080225094594014323720756011293159013828636368189572087663571860909081367795724551 : Int) * (((45 * 2 ^ 400 : Nat) : Int) : Int) = (-32393264275198418904745466272542038452023743801949669843301672065796726800571916265754822665614548279979482591835924671 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((45 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G035082P00AtanDown ^ 2)) * q11EdgeS000G035082P00AtanH1) = N3.frac (-32393264275198418904745466272542038452023743801949669843301672065796726800571916265754822665614548279979482591835924671) (((45 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt27 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((45 * 2 ^ 400 : Nat) : Int) + (-32393264275198418904745466272542038452023743801949669843301672065796726800571916265754822665614548279979482591835924671 : Int) * 1) * (((45 * 2 ^ 400 : Nat) : Int) : Int) = (116168851249635688115611617273862992306384736933513108407536369372263346263957281842068286074940587866335663256181801277249 : Int) * 1 * ((45 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G035082P00AtanDown ^ 2)) * q11EdgeS000G035082P00AtanH1)) = N3.frac (116168851249635688115611617273862992306384736933513108407536369372263346263957281842068286074940587866335663256181801277249) (((45 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (116168851249635688115611617273862992306384736933513108407536369372263346263957281842068286074940587866335663256181801277249 : Int) * ((45 * 2 ^ 400 : Nat) : Int) = (116168851249635688115611617273862992306384736933513108407536369372263346263957281842068286074940587866335663256181801277249 : Int) * ((45 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G035082P00AtanDown ^ 2)) * q11EdgeS000G035082P00AtanH1)) = q11EdgeS000G035082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082P00AtanDown ^ 2) 0 5 q11EdgeS000G035082P00AtanH1 q11EdgeS000G035082P00AtanH0 q11EdgeS000G035082P00AtanH1_exact hBridge33
theorem q11EdgeS000G035082P00AtanP0_exact : (q11EdgeS000G035082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G035082P00AtanP0 := by
  have hBridge1 : q11EdgeS000G035082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G035082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_432b5bf5cb0e20bd : q11EdgeS000G035082P00AtanP1 = N3.frac (1011539388055552554121) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G035082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P00AtanP1_exact : (q11EdgeS000G035082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G035082P00AtanP1 := by
  have hBridge1 : q11EdgeS000G035082P00AtanP1 = N3.frac (1011539388055552554121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_432b5bf5cb0e20bd
  have hBridge2 : q11EdgeS000G035082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G035082P00AtanDown = N3.frac (31804707011) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31804707011 : Int) * (31804707011 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1011539388055552554121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G035082P00AtanDown * q11EdgeS000G035082P00AtanDown) = N3.frac (1011539388055552554121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P00AtanDown ^ 2) = (q11EdgeS000G035082P00AtanDown * q11EdgeS000G035082P00AtanDown) := pow_two q11EdgeS000G035082P00AtanDown
  have hBridge10 : (q11EdgeS000G035082P00AtanDown ^ 2) = N3.frac (1011539388055552554121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1011539388055552554121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1011539388055552554121 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082P00AtanP0 * (q11EdgeS000G035082P00AtanDown ^ 2)) = N3.frac (1011539388055552554121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1011539388055552554121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1011539388055552554121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082P00AtanP0 * (q11EdgeS000G035082P00AtanDown ^ 2)) = q11EdgeS000G035082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P00AtanDown ^ 2) 0 q11EdgeS000G035082P00AtanP0 q11EdgeS000G035082P00AtanP1 q11EdgeS000G035082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e5bf234acec76dc1 : q11EdgeS000G035082P00AtanP2 = N3.frac (1023211933587801737197872522165366634082641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G035082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P00AtanP2_exact : (q11EdgeS000G035082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G035082P00AtanP2 := by
  have hBridge1 : q11EdgeS000G035082P00AtanP2 = N3.frac (1023211933587801737197872522165366634082641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e5bf234acec76dc1
  have hBridge2 : q11EdgeS000G035082P00AtanP1 = N3.frac (1011539388055552554121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_432b5bf5cb0e20bd
  have hBridge3 : q11EdgeS000G035082P00AtanDown = N3.frac (31804707011) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31804707011 : Int) * (31804707011 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1011539388055552554121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G035082P00AtanDown * q11EdgeS000G035082P00AtanDown) = N3.frac (1011539388055552554121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P00AtanDown ^ 2) = (q11EdgeS000G035082P00AtanDown * q11EdgeS000G035082P00AtanDown) := pow_two q11EdgeS000G035082P00AtanDown
  have hBridge10 : (q11EdgeS000G035082P00AtanDown ^ 2) = N3.frac (1011539388055552554121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1011539388055552554121 : Int) * (1011539388055552554121 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1023211933587801737197872522165366634082641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082P00AtanP1 * (q11EdgeS000G035082P00AtanDown ^ 2)) = N3.frac (1023211933587801737197872522165366634082641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1023211933587801737197872522165366634082641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1023211933587801737197872522165366634082641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082P00AtanP1 * (q11EdgeS000G035082P00AtanDown ^ 2)) = q11EdgeS000G035082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P00AtanDown ^ 2) 1 q11EdgeS000G035082P00AtanP1 q11EdgeS000G035082P00AtanP2 q11EdgeS000G035082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3cc65fb8cbd6ddbc : q11EdgeS000G035082P00AtanP3 = N3.frac (1035019173152543649828362219684274032009224920615391517339113561) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G035082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P00AtanP3_exact : (q11EdgeS000G035082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G035082P00AtanP3 := by
  have hBridge1 : q11EdgeS000G035082P00AtanP3 = N3.frac (1035019173152543649828362219684274032009224920615391517339113561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3cc65fb8cbd6ddbc
  have hBridge2 : q11EdgeS000G035082P00AtanP2 = N3.frac (1023211933587801737197872522165366634082641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e5bf234acec76dc1
  have hBridge3 : q11EdgeS000G035082P00AtanDown = N3.frac (31804707011) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31804707011 : Int) * (31804707011 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1011539388055552554121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G035082P00AtanDown * q11EdgeS000G035082P00AtanDown) = N3.frac (1011539388055552554121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P00AtanDown ^ 2) = (q11EdgeS000G035082P00AtanDown * q11EdgeS000G035082P00AtanDown) := pow_two q11EdgeS000G035082P00AtanDown
  have hBridge10 : (q11EdgeS000G035082P00AtanDown ^ 2) = N3.frac (1011539388055552554121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1023211933587801737197872522165366634082641 : Int) * (1011539388055552554121 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1035019173152543649828362219684274032009224920615391517339113561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082P00AtanP2 * (q11EdgeS000G035082P00AtanDown ^ 2)) = N3.frac (1035019173152543649828362219684274032009224920615391517339113561) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1035019173152543649828362219684274032009224920615391517339113561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1035019173152543649828362219684274032009224920615391517339113561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082P00AtanP2 * (q11EdgeS000G035082P00AtanDown ^ 2)) = q11EdgeS000G035082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P00AtanDown ^ 2) 2 q11EdgeS000G035082P00AtanP2 q11EdgeS000G035082P00AtanP3 q11EdgeS000G035082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_bb46489d9816a2cb : q11EdgeS000G035082P00AtanP4 = N3.frac (1046962661036487992823497176037657072132706111249429072603346785849026084007617534881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G035082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P00AtanP4_exact : (q11EdgeS000G035082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G035082P00AtanP4 := by
  have hBridge1 : q11EdgeS000G035082P00AtanP4 = N3.frac (1046962661036487992823497176037657072132706111249429072603346785849026084007617534881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bb46489d9816a2cb
  have hBridge2 : q11EdgeS000G035082P00AtanP3 = N3.frac (1035019173152543649828362219684274032009224920615391517339113561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3cc65fb8cbd6ddbc
  have hBridge3 : q11EdgeS000G035082P00AtanDown = N3.frac (31804707011) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31804707011 : Int) * (31804707011 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1011539388055552554121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G035082P00AtanDown * q11EdgeS000G035082P00AtanDown) = N3.frac (1011539388055552554121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P00AtanDown ^ 2) = (q11EdgeS000G035082P00AtanDown * q11EdgeS000G035082P00AtanDown) := pow_two q11EdgeS000G035082P00AtanDown
  have hBridge10 : (q11EdgeS000G035082P00AtanDown ^ 2) = N3.frac (1011539388055552554121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1035019173152543649828362219684274032009224920615391517339113561 : Int) * (1011539388055552554121 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1046962661036487992823497176037657072132706111249429072603346785849026084007617534881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082P00AtanP3 * (q11EdgeS000G035082P00AtanDown ^ 2)) = N3.frac (1046962661036487992823497176037657072132706111249429072603346785849026084007617534881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1046962661036487992823497176037657072132706111249429072603346785849026084007617534881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1046962661036487992823497176037657072132706111249429072603346785849026084007617534881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082P00AtanP3 * (q11EdgeS000G035082P00AtanDown ^ 2)) = q11EdgeS000G035082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P00AtanDown ^ 2) 3 q11EdgeS000G035082P00AtanP3 q11EdgeS000G035082P00AtanP4 q11EdgeS000G035082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5db372be6ca44596 : q11EdgeS000G035082P00AtanP5 = N3.frac (1059043969461861959819924402645953886171312003390797956589968329995639166099711447038569258510745357794601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G035082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P00AtanP5_exact : (q11EdgeS000G035082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G035082P00AtanP5 := by
  have hBridge1 : q11EdgeS000G035082P00AtanP5 = N3.frac (1059043969461861959819924402645953886171312003390797956589968329995639166099711447038569258510745357794601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5db372be6ca44596
  have hBridge2 : q11EdgeS000G035082P00AtanP4 = N3.frac (1046962661036487992823497176037657072132706111249429072603346785849026084007617534881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bb46489d9816a2cb
  have hBridge3 : q11EdgeS000G035082P00AtanDown = N3.frac (31804707011) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31804707011 : Int) * (31804707011 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1011539388055552554121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G035082P00AtanDown * q11EdgeS000G035082P00AtanDown) = N3.frac (1011539388055552554121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P00AtanDown ^ 2) = (q11EdgeS000G035082P00AtanDown * q11EdgeS000G035082P00AtanDown) := pow_two q11EdgeS000G035082P00AtanDown
  have hBridge10 : (q11EdgeS000G035082P00AtanDown ^ 2) = N3.frac (1011539388055552554121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1046962661036487992823497176037657072132706111249429072603346785849026084007617534881 : Int) * (1011539388055552554121 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1059043969461861959819924402645953886171312003390797956589968329995639166099711447038569258510745357794601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082P00AtanP4 * (q11EdgeS000G035082P00AtanDown ^ 2)) = N3.frac (1059043969461861959819924402645953886171312003390797956589968329995639166099711447038569258510745357794601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1059043969461861959819924402645953886171312003390797956589968329995639166099711447038569258510745357794601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1059043969461861959819924402645953886171312003390797956589968329995639166099711447038569258510745357794601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082P00AtanP4 * (q11EdgeS000G035082P00AtanDown ^ 2)) = q11EdgeS000G035082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P00AtanDown ^ 2) 4 q11EdgeS000G035082P00AtanP4 q11EdgeS000G035082P00AtanP5 q11EdgeS000G035082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7a030fcb6e47bfd4 : q11EdgeS000G035082P00AtanP6 = N3.frac (1071264688793375133606775678227081252486068555930183773386611370460011309003091196582730288793666494555216746593122081254100721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G035082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P00AtanP6_exact : (q11EdgeS000G035082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G035082P00AtanP6 := by
  have hBridge1 : q11EdgeS000G035082P00AtanP6 = N3.frac (1071264688793375133606775678227081252486068555930183773386611370460011309003091196582730288793666494555216746593122081254100721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7a030fcb6e47bfd4
  have hBridge2 : q11EdgeS000G035082P00AtanP5 = N3.frac (1059043969461861959819924402645953886171312003390797956589968329995639166099711447038569258510745357794601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5db372be6ca44596
  have hBridge3 : q11EdgeS000G035082P00AtanDown = N3.frac (31804707011) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31804707011 : Int) * (31804707011 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1011539388055552554121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G035082P00AtanDown * q11EdgeS000G035082P00AtanDown) = N3.frac (1011539388055552554121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P00AtanDown ^ 2) = (q11EdgeS000G035082P00AtanDown * q11EdgeS000G035082P00AtanDown) := pow_two q11EdgeS000G035082P00AtanDown
  have hBridge10 : (q11EdgeS000G035082P00AtanDown ^ 2) = N3.frac (1011539388055552554121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1059043969461861959819924402645953886171312003390797956589968329995639166099711447038569258510745357794601 : Int) * (1011539388055552554121 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1071264688793375133606775678227081252486068555930183773386611370460011309003091196582730288793666494555216746593122081254100721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082P00AtanP5 * (q11EdgeS000G035082P00AtanDown ^ 2)) = N3.frac (1071264688793375133606775678227081252486068555930183773386611370460011309003091196582730288793666494555216746593122081254100721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1071264688793375133606775678227081252486068555930183773386611370460011309003091196582730288793666494555216746593122081254100721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1071264688793375133606775678227081252486068555930183773386611370460011309003091196582730288793666494555216746593122081254100721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082P00AtanP5 * (q11EdgeS000G035082P00AtanDown ^ 2)) = q11EdgeS000G035082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P00AtanDown ^ 2) 5 q11EdgeS000G035082P00AtanP5 q11EdgeS000G035082P00AtanP6 q11EdgeS000G035082P00AtanP5_exact hBridge19
def q11EdgeS000G035082P00AtanSeries : QI := ⟨((58066292756963322999196508591441254158821855535146816353666218176784989714232039946361377202437800683925542577284550001103915772159683960392316877061190256937 : Rat) / (585 * 2 ^ 520)), ((58066292758789545904197777407046793750046741035746928071616155620293339069168165861655105687921270934274128093589666910069787231383060246148409322597366953687 : Rat) / (585 * 2 ^ 520))⟩
def q11EdgeS000G035082P00AtanShifted : QI := ⟨((58066292756963322999196508591441254158821855535146816353666218176784989714232039946361377202437800683925542577284550001103915772159683960392316877061190256937 : Rat) / (585 * 2 ^ 520)), ((58066292758789545904197777407046793750046741035746928071616155620293339069168165861655105687921270934274128093589666910069787231383060246148409322597366953687 : Rat) / (585 * 2 ^ 520))⟩
def q11EdgeS000G035082P00AtanPositive : QI := ⟨((59051883692603952297312284855776521114245023445838414170431892203533637044915986600977358326152363797667324643759007568153190979767476063959335953903813592803779065003468741 : Rat) / (11157989501953125 * 2 ^ 520)), ((59051883692638784735114428627778675584677036297920793498171731501209111851056419506638990585353462091478699861020751002975658160298661539130146335850105750707944132988540987 : Rat) / (11157989501953125 * 2 ^ 520))⟩
def q11EdgeS000G035082P00AtanValue : QI := ⟨((847656492661 : Rat) / 549755813888), ((423828246331 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_16ac7604a6364237 : q11EdgeS000G035082P00AtanSeries.lo = N3.frac (58066292756963322999196508591441254158821855535146816353666218176784989714232039946361377202437800683925542577284550001103915772159683960392316877061190256937) (((585 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G035082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7926ce1e19ac3194 : q11EdgeS000G035082P00AtanSeries.hi = N3.frac (58066292758789545904197777407046793750046741035746928071616155620293339069168165861655105687921270934274128093589666910069787231383060246148409322597366953687) (((585 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G035082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P00AtanSeries_exact : atser q11EdgeS000G035082P00AtanRatio = q11EdgeS000G035082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G035082P00AtanRatio q11EdgeS000G035082P00AtanDown q11EdgeS000G035082P00AtanUp q11EdgeS000G035082P00AtanH0 q11EdgeS000G035082P00AtanP6 q11EdgeS000G035082P00AtanSeries
    q11EdgeS000G035082P00AtanDown_exact q11EdgeS000G035082P00AtanUp_exact q11EdgeS000G035082P00AtanH0_exact q11EdgeS000G035082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082P00AtanDown = N3.frac (31804707011) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G035082P00AtanUp = N3.frac (7951176753) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G035082P00AtanH0 = N3.frac (116168851249635688115611617273862992306384736933513108407536369372263346263957281842068286074940587866335663256181801277249) (((45 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a283a0c30fa3dffa
  have hBridge7 : q11EdgeS000G035082P00AtanP6 = N3.frac (1071264688793375133606775678227081252486068555930183773386611370460011309003091196582730288793666494555216746593122081254100721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7a030fcb6e47bfd4
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (31804707011 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31804707011 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G035082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt14 : (((45 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt15 : (31804707011 : Int) * (116168851249635688115611617273862992306384736933513108407536369372263346263957281842068286074940587866335663256181801277249 : Int) * (((45 * 2 ^ 440 : Nat) : Int) : Int) = (3694716277799104281006402182463079018460313702812694999829575012211509717859602818406932212868416586320907400043220424173130025092739 : Int) * 1099511627776 * ((45 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G035082P00AtanDown * q11EdgeS000G035082P00AtanH0) = N3.frac (3694716277799104281006402182463079018460313702812694999829575012211509717859602818406932212868416586320907400043220424173130025092739) (((45 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (31804707011 : Int) * (1071264688793375133606775678227081252486068555930183773386611370460011309003091196582730288793666494555216746593122081254100721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (34071259558303391242176480130413131161010325780619361483947593867601839974589902000627141257517979491776095386994880222041208873688854931 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G035082P00AtanDown * q11EdgeS000G035082P00AtanP6) = N3.frac (34071259558303391242176480130413131161010325780619361483947593867601839974589902000627141257517979491776095386994880222041208873688854931) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (34071259558303391242176480130413131161010325780619361483947593867601839974589902000627141257517979491776095386994880222041208873688854931 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (34071259558303391242176480130413131161010325780619361483947593867601839974589902000627141257517979491776095386994880222041208873688854931 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G035082P00AtanDown * q11EdgeS000G035082P00AtanP6) / (13 : Rat)) = N3.frac (34071259558303391242176480130413131161010325780619361483947593867601839974589902000627141257517979491776095386994880222041208873688854931) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((45 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt32 : ((3694716277799104281006402182463079018460313702812694999829575012211509717859602818406932212868416586320907400043220424173130025092739 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (34071259558303391242176480130413131161010325780619361483947593867601839974589902000627141257517979491776095386994880222041208873688854931 : Int) * ((45 * 2 ^ 440 : Nat) : Int)) * (((585 * 2 ^ 520 : Nat) : Int) : Int) = (58066292756963322999196508591441254158821855535146816353666218176784989714232039946361377202437800683925542577284550001103915772159683960392316877061190256937 : Int) * ((45 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G035082P00AtanDown * q11EdgeS000G035082P00AtanH0) - ((q11EdgeS000G035082P00AtanDown * q11EdgeS000G035082P00AtanP6) / (13 : Rat))) = N3.frac (58066292756963322999196508591441254158821855535146816353666218176784989714232039946361377202437800683925542577284550001103915772159683960392316877061190256937) (((585 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((45 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt37 : ((3694716277799104281006402182463079018460313702812694999829575012211509717859602818406932212868416586320907400043220424173130025092739 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (34071259558303391242176480130413131161010325780619361483947593867601839974589902000627141257517979491776095386994880222041208873688854931 : Int) * ((45 * 2 ^ 440 : Nat) : Int)) * (((585 * 2 ^ 520 : Nat) : Int) : Int) = (58066292756963323002262921951688559370617738746883998158157147497040732247787323394445542800150891863981985290461168155363764356989223180376025675693187200727 : Int) * ((45 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G035082P00AtanDown * q11EdgeS000G035082P00AtanH0) + ((q11EdgeS000G035082P00AtanDown * q11EdgeS000G035082P00AtanP6) / (13 : Rat))) = N3.frac (58066292756963323002262921951688559370617738746883998158157147497040732247787323394445542800150891863981985290461168155363764356989223180376025675693187200727) (((585 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((7951176753 : Int) * 1099511627776 - (31804707011 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G035082P00AtanUp - q11EdgeS000G035082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt47 : ((58066292756963323002262921951688559370617738746883998158157147497040732247787323394445542800150891863981985290461168155363764356989223180376025675693187200727 : Int) * 1099511627776 + (1 : Int) * ((585 * 2 ^ 520 : Nat) : Int)) * (((585 * 2 ^ 520 : Nat) : Int) : Int) = (58066292758789545904197777407046793750046741035746928071616155620293339069168165861655105687921270934274128093589666910069787231383060246148409322597366953687 : Int) * ((585 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G035082P00AtanDown * q11EdgeS000G035082P00AtanH0) + ((q11EdgeS000G035082P00AtanDown * q11EdgeS000G035082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G035082P00AtanUp - q11EdgeS000G035082P00AtanDown)) = N3.frac (58066292758789545904197777407046793750046741035746928071616155620293339069168165861655105687921270934274128093589666910069787231383060246148409322597366953687) (((585 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G035082P00AtanSeries.lo = N3.frac (58066292756963322999196508591441254158821855535146816353666218176784989714232039946361377202437800683925542577284550001103915772159683960392316877061190256937) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_16ac7604a6364237
  have hBridge52 : q11EdgeS000G035082P00AtanSeries.hi = N3.frac (58066292758789545904197777407046793750046741035746928071616155620293339069168165861655105687921270934274128093589666910069787231383060246148409322597366953687) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7926ce1e19ac3194
  have hInt53 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt54 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt55 : (58066292756963322999196508591441254158821855535146816353666218176784989714232039946361377202437800683925542577284550001103915772159683960392316877061190256937 : Int) * ((585 * 2 ^ 520 : Nat) : Int) = (58066292756963322999196508591441254158821855535146816353666218176784989714232039946361377202437800683925542577284550001103915772159683960392316877061190256937 : Int) * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G035082P00AtanDown * q11EdgeS000G035082P00AtanH0) - ((q11EdgeS000G035082P00AtanDown * q11EdgeS000G035082P00AtanP6) / (13 : Rat))) = q11EdgeS000G035082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt58 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt59 : (58066292758789545904197777407046793750046741035746928071616155620293339069168165861655105687921270934274128093589666910069787231383060246148409322597366953687 : Int) * ((585 * 2 ^ 520 : Nat) : Int) = (58066292758789545904197777407046793750046741035746928071616155620293339069168165861655105687921270934274128093589666910069787231383060246148409322597366953687 : Int) * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G035082P00AtanDown * q11EdgeS000G035082P00AtanH0) + ((q11EdgeS000G035082P00AtanDown * q11EdgeS000G035082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G035082P00AtanUp - q11EdgeS000G035082P00AtanDown)) = q11EdgeS000G035082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ef2f005ceb57ed6f : q11EdgeS000G035082P00AtanShifted.lo = N3.frac (58066292756963322999196508591441254158821855535146816353666218176784989714232039946361377202437800683925542577284550001103915772159683960392316877061190256937) (((585 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G035082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a5d44f84889628a9 : q11EdgeS000G035082P00AtanShifted.hi = N3.frac (58066292758789545904197777407046793750046741035746928071616155620293339069168165861655105687921270934274128093589666910069787231383060246148409322597366953687) (((585 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G035082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P00AtanShifted_exact : atanS q11EdgeS000G035082P00AtanReduced = q11EdgeS000G035082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G035082P00AtanReduced q11EdgeS000G035082P00AtanRatio q11EdgeS000G035082P00AtanIndex q11EdgeS000G035082P00AtanSeries q11EdgeS000G035082P00AtanShifted
    q11EdgeS000G035082P00AtanIndex_exact q11EdgeS000G035082P00AtanRatio_exact q11EdgeS000G035082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082P00AtanSeries.lo = N3.frac (58066292756963322999196508591441254158821855535146816353666218176784989714232039946361377202437800683925542577284550001103915772159683960392316877061190256937) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_16ac7604a6364237
  have hBridge5 : q11EdgeS000G035082P00AtanSeries.hi = N3.frac (58066292758789545904197777407046793750046741035746928071616155620293339069168165861655105687921270934274128093589666910069787231383060246148409322597366953687) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7926ce1e19ac3194
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt8 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt9 : ((0 : Int) * ((585 * 2 ^ 520 : Nat) : Int) + (58066292756963322999196508591441254158821855535146816353666218176784989714232039946361377202437800683925542577284550001103915772159683960392316877061190256937 : Int) * 1) * (((585 * 2 ^ 520 : Nat) : Int) : Int) = (58066292756963322999196508591441254158821855535146816353666218176784989714232039946361377202437800683925542577284550001103915772159683960392316877061190256937 : Int) * 1 * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G035082P00AtanSeries.lo) = N3.frac (58066292756963322999196508591441254158821855535146816353666218176784989714232039946361377202437800683925542577284550001103915772159683960392316877061190256937) (((585 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt13 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt14 : ((0 : Int) * ((585 * 2 ^ 520 : Nat) : Int) + (58066292758789545904197777407046793750046741035746928071616155620293339069168165861655105687921270934274128093589666910069787231383060246148409322597366953687 : Int) * 1) * (((585 * 2 ^ 520 : Nat) : Int) : Int) = (58066292758789545904197777407046793750046741035746928071616155620293339069168165861655105687921270934274128093589666910069787231383060246148409322597366953687 : Int) * 1 * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G035082P00AtanSeries.hi) = N3.frac (58066292758789545904197777407046793750046741035746928071616155620293339069168165861655105687921270934274128093589666910069787231383060246148409322597366953687) (((585 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G035082P00AtanShifted.lo = N3.frac (58066292756963322999196508591441254158821855535146816353666218176784989714232039946361377202437800683925542577284550001103915772159683960392316877061190256937) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ef2f005ceb57ed6f
  have hBridge17 : q11EdgeS000G035082P00AtanShifted.hi = N3.frac (58066292758789545904197777407046793750046741035746928071616155620293339069168165861655105687921270934274128093589666910069787231383060246148409322597366953687) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a5d44f84889628a9
  have hInt18 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt19 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt20 : (58066292756963322999196508591441254158821855535146816353666218176784989714232039946361377202437800683925542577284550001103915772159683960392316877061190256937 : Int) * ((585 * 2 ^ 520 : Nat) : Int) = (58066292756963322999196508591441254158821855535146816353666218176784989714232039946361377202437800683925542577284550001103915772159683960392316877061190256937 : Int) * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G035082P00AtanSeries.lo) = q11EdgeS000G035082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt23 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt24 : (58066292758789545904197777407046793750046741035746928071616155620293339069168165861655105687921270934274128093589666910069787231383060246148409322597366953687 : Int) * ((585 * 2 ^ 520 : Nat) : Int) = (58066292758789545904197777407046793750046741035746928071616155620293339069168165861655105687921270934274128093589666910069787231383060246148409322597366953687 : Int) * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G035082P00AtanSeries.hi) = q11EdgeS000G035082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G035082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ab053987f8064a0d : q11EdgeS000G035082P00AtanPositive.lo = N3.frac (59051883692603952297312284855776521114245023445838414170431892203533637044915986600977358326152363797667324643759007568153190979767476063959335953903813592803779065003468741) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G035082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dcc1eeeab7b471d1 : q11EdgeS000G035082P00AtanPositive.hi = N3.frac (59051883692638784735114428627778675584677036297920793498171731501209111851056419506638990585353462091478699861020751002975658160298661539130146335850105750707944132988540987) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G035082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P00AtanPositive_exact : atanP q11EdgeS000G035082P00AtanMagnitude = q11EdgeS000G035082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G035082P00AtanMagnitude q11EdgeS000G035082P00AtanReduced q11EdgeS000G035082P00AtanShifted q11EdgeS000G035082P00AtanPositive
    q11EdgeS000G035082P00AtanReduced_exact q11EdgeS000G035082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082P00AtanMagnitude = N3.frac (107805157797941424879) (3118394905000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3118394905000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3118394904999999999 rfl
  have hInt7 : (1 : Int) * 3118394905000000000 < (107805157797941424879 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104686762892941424878 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G035082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G035082P00AtanShifted.lo = N3.frac (58066292756963322999196508591441254158821855535146816353666218176784989714232039946361377202437800683925542577284550001103915772159683960392316877061190256937) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ef2f005ceb57ed6f
  have hBridge24 : q11EdgeS000G035082P00AtanShifted.hi = N3.frac (58066292758789545904197777407046793750046741035746928071616155620293339069168165861655105687921270934274128093589666910069787231383060246148409322597366953687) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a5d44f84889628a9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt32 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt33 : ((157079632679489661923 : Int) * ((585 * 2 ^ 520 : Nat) : Int) - (58066292758789545904197777407046793750046741035746928071616155620293339069168165861655105687921270934274128093589666910069787231383060246148409322597366953687 : Int) * 100000000000000000000) * (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) = (59051883692603952297312284855776521114245023445838414170431892203533637044915986600977358326152363797667324643759007568153190979767476063959335953903813592803779065003468741 : Int) * 100000000000000000000 * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G035082P00AtanShifted.hi) = N3.frac (59051883692603952297312284855776521114245023445838414170431892203533637044915986600977358326152363797667324643759007568153190979767476063959335953903813592803779065003468741) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt42 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt43 : ((314159265358979323847 : Int) * ((585 * 2 ^ 520 : Nat) : Int) - (58066292756963322999196508591441254158821855535146816353666218176784989714232039946361377202437800683925542577284550001103915772159683960392316877061190256937 : Int) * 200000000000000000000) * (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) = (59051883692638784735114428627778675584677036297920793498171731501209111851056419506638990585353462091478699861020751002975658160298661539130146335850105750707944132988540987 : Int) * 200000000000000000000 * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G035082P00AtanShifted.lo) = N3.frac (59051883692638784735114428627778675584677036297920793498171731501209111851056419506638990585353462091478699861020751002975658160298661539130146335850105750707944132988540987) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G035082P00AtanPositive.lo = N3.frac (59051883692603952297312284855776521114245023445838414170431892203533637044915986600977358326152363797667324643759007568153190979767476063959335953903813592803779065003468741) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ab053987f8064a0d
  have hBridge46 : q11EdgeS000G035082P00AtanPositive.hi = N3.frac (59051883692638784735114428627778675584677036297920793498171731501209111851056419506638990585353462091478699861020751002975658160298661539130146335850105750707944132988540987) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dcc1eeeab7b471d1
  have hInt47 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt48 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt49 : (59051883692603952297312284855776521114245023445838414170431892203533637044915986600977358326152363797667324643759007568153190979767476063959335953903813592803779065003468741 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) = (59051883692603952297312284855776521114245023445838414170431892203533637044915986600977358326152363797667324643759007568153190979767476063959335953903813592803779065003468741 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G035082P00AtanShifted.hi) = q11EdgeS000G035082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt52 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt53 : (59051883692638784735114428627778675584677036297920793498171731501209111851056419506638990585353462091478699861020751002975658160298661539130146335850105750707944132988540987 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) = (59051883692638784735114428627778675584677036297920793498171731501209111851056419506638990585353462091478699861020751002975658160298661539130146335850105750707944132988540987 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G035082P00AtanShifted.lo) = q11EdgeS000G035082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G035082P00AtanValue_exact : atanI q11EdgeS000G035082P00AtanArgument = q11EdgeS000G035082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G035082P00AtanArgument q11EdgeS000G035082P00AtanMagnitude q11EdgeS000G035082P00AtanPositive q11EdgeS000G035082P00AtanValue
    q11EdgeS000G035082P00AtanMagnitude_exact q11EdgeS000G035082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082P00AtanArgument = N3.frac (107805157797941424879) (3118394905000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3118394905000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3118394904999999999 rfl
  have hInt7 : (0 : Int) * 3118394905000000000 ≤ (107805157797941424879 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 107805157797941424879 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G035082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G035082P00AtanPositive.lo = N3.frac (59051883692603952297312284855776521114245023445838414170431892203533637044915986600977358326152363797667324643759007568153190979767476063959335953903813592803779065003468741) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ab053987f8064a0d
  have hBridge10 : q11EdgeS000G035082P00AtanPositive.hi = N3.frac (59051883692638784735114428627778675584677036297920793498171731501209111851056419506638990585353462091478699861020751002975658160298661539130146335850105750707944132988540987) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dcc1eeeab7b471d1
  have hInt11 : 0 < ((11157989501953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt12 : (1695312985322 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) ≤ (59051883692603952297312284855776521114245023445838414170431892203533637044915986600977358326152363797667324643759007568153190979767476063959335953903813592803779065003468741 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4367155785111563178452118181663857260927493693803224351733732156140663396025250288606701379189950715217215371706045185318461323979523929275284403430817126235230503243350016 rfl
  have hInt13 : (59051883692603952297312284855776521114245023445838414170431892203533637044915986600977358326152363797667324643759007568153190979767476063959335953903813592803779065003468741 : Int) * 1099511627776 < ((1695312985322 : Int)+1) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 33931514327273296700702201271219052820007218244900633685220776850584102021909442003527558701023127923448158832586407645489380577607335169448659369364882073764769496756649983 rfl
  have hBridge14 : (rdn q11EdgeS000G035082P00AtanPositive.lo) = N3.frac (1695312985322) 1099511627776 := root129_rdn_cert (1695312985322 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((11157989501953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt16 : ((1695312985324 : Int)-1) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) < (59051883692638784735114428627778675584677036297920793498171731501209111851056419506638990585353462091478699861020751002975658160298661539130146335850105750707944132988540987 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4367156059968077875767275092478660113241987645422663546593140242561322131425289579784379654498344313117018640745843596691617558418419525359314175507276436699720171663654911 rfl
  have hInt17 : (59051883692638784735114428627778675584677036297920793498171731501209111851056419506638990585353462091478699861020751002975658160298661539130146335850105750707944132988540987 : Int) * 1099511627776 ≤ (1695312985324 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 33931514052416782003387044360404249967692724293281194490361368764163443286509402712349880425714734325548355563546609234116224343168439573364629597288422763300279828336345088 rfl
  have hBridge18 : (rup q11EdgeS000G035082P00AtanPositive.hi) = N3.frac (1695312985324) 1099511627776 := root129_rup_cert (1695312985324 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G035082P00AtanValue.lo = N3.frac (847656492661) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G035082P00AtanValue.hi = N3.frac (423828246331) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1695312985322 : Int) * 549755813888 = (847656492661 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G035082P00AtanPositive.lo) = q11EdgeS000G035082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1695312985324 : Int) * 274877906944 = (423828246331 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G035082P00AtanPositive.hi) = q11EdgeS000G035082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G035082P00 : EV := ⟨⟨((-221990033745 : Rat) / 549755813888), ((-443980067487 : Rat) / 1099511627776)⟩, ⟨((1688804168009 : Rat) / 2199023255552), ((1688804168011 : Rat) / 2199023255552)⟩, ⟨((847656492661 : Rat) / 549755813888), ((423828246331 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G035082P00AtU_exact : edge q11EdgeS000G035082P00U q11EdgeS000G035082Y = q11EdgeS000G035082P00 := by
  refine q11Edge082_exact q11EdgeS000G035082P00U q11EdgeS000G035082Y q11EdgeS000G035082P00LogArgument q11EdgeS000G035082P00AtanArgument q11EdgeS000G035082P00LogValue q11EdgeS000G035082P00AtanValue q11EdgeS000G035082P00
    q11EdgeS000G035082P00LogArgument_exact q11EdgeS000G035082P00AtanArgument_exact q11EdgeS000G035082P00LogValue_exact q11EdgeS000G035082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082P00U = N3.frac (107805157797941424879) (50037086961665605000) := rfl
  have hBridge5 : q11EdgeS000G035082Y = N3.frac (623678981000000) (10007417392333121) := rfl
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
  have hInt17 : 0 < (50037086961665605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50037086961665604999 rfl
  have hInt18 : (0 : Int) * 50037086961665605000 ≤ (107805157797941424879 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 107805157797941424879 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G035082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (10007417392333121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10007417392333120 rfl
  have hInt22 : (0 : Int) * 10007417392333121 ≤ (623678981000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 623678981000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G035082P00LogValue.lo = N3.frac (1688804168009) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G035082P00LogValue.hi = N3.frac (1688804168011) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1688804168009 : Int) * (2199023255552 : Int) = (1688804168009 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P00LogValue.lo) = N3.frac (1688804168009) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1688804168011 : Int) * (2199023255552 : Int) = (1688804168011 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P00LogValue.hi) = N3.frac (1688804168011) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G035082P00AtanValue.lo = N3.frac (847656492661) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G035082P00AtanValue.hi = N3.frac (423828246331) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1688804168009 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-510219087543 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P00LogValue.lo) - (1 : Rat)) = N3.frac (-510219087543) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (110032717868780430931483688960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (107805157797941424879 : Int) * (-510219087543 : Int) * (110032717868780430931483688960000 : Int) = (-55004249244094804965524659182297 : Int) * 50037086961665605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G035082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P00LogValue.lo) - (1 : Rat))) = N3.frac (-55004249244094804965524659182297) (110032717868780430931483688960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (10007417392333121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (85963060834984711665221632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (623678981000000 : Int) * (847656492661 : Int) * (85963060834984711665221632 : Int) = (8260399024700725913140625 : Int) * 10007417392333121 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G035082Y * q11EdgeS000G035082P00AtanValue.lo) = N3.frac (8260399024700725913140625) (85963060834984711665221632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (110032717868780430931483688960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (85963060834984711665221632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (110032717868780430931483688960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-55004249244094804965524659182297 : Int) * 85963060834984711665221632 + (8260399024700725913140625 : Int) * 110032717868780430931483688960000) * (110032717868780430931483688960000 : Int) = (-44430938492477875796704659182297 : Int) * 110032717868780430931483688960000 * 85963060834984711665221632 := rfl
  have hBridge57 : ((q11EdgeS000G035082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082P00AtanValue.lo)) = N3.frac (-44430938492477875796704659182297) (110032717868780430931483688960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1688804168011 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-510219087541 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P00LogValue.hi) - (1 : Rat)) = N3.frac (-510219087541) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (110032717868780430931483688960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (107805157797941424879 : Int) * (-510219087541 : Int) * (110032717868780430931483688960000 : Int) = (-55004249243879194649928776332539 : Int) * 50037086961665605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G035082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P00LogValue.hi) - (1 : Rat))) = N3.frac (-55004249243879194649928776332539) (110032717868780430931483688960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (10007417392333121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (42981530417492355832610816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (623678981000000 : Int) * (423828246331 : Int) * (42981530417492355832610816 : Int) = (4130199512355235448609375 : Int) * 10007417392333121 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G035082Y * q11EdgeS000G035082P00AtanValue.hi) = N3.frac (4130199512355235448609375) (42981530417492355832610816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (110032717868780430931483688960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (42981530417492355832610816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (6472512815810613584204922880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-55004249243879194649928776332539 : Int) * 42981530417492355832610816 + (4130199512355235448609375 : Int) * 110032717868780430931483688960000) * (6472512815810613584204922880000 : Int) = (-2613584617191164229499339784267 : Int) * 110032717868780430931483688960000 * 42981530417492355832610816 := rfl
  have hBridge77 : ((q11EdgeS000G035082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082P00AtanValue.hi)) = N3.frac (-2613584617191164229499339784267) (6472512815810613584204922880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (110032717868780430931483688960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-443980067490 : Int) * 110032717868780430931483688960000 ≤ (-44430938492477875796704659182297 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9579940049919116044288317718528 rfl
  have hInt80 : (-44430938492477875796704659182297 : Int) * 1099511627776 < ((-443980067490 : Int)+1) * 110032717868780430931483688960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100452777818861314887195371241471 rfl
  have hBridge81 : (rdn ((q11EdgeS000G035082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082P00AtanValue.lo))) = N3.frac (-443980067490) 1099511627776 := root129_rdn_cert (-443980067490 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (6472512815810613584204922880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-443980067487 : Int)-1) * 6472512815810613584204922880000 < (-2613584617191164229499339784267 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2370317600627307367509480439807 rfl
  have hInt84 : (-2613584617191164229499339784267 : Int) * 1099511627776 ≤ (-443980067487 : Int) * 6472512815810613584204922880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4102195215183306216695442440192 rfl
  have hBridge85 : (rup ((q11EdgeS000G035082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082P00AtanValue.hi))) = N3.frac (-443980067487) 1099511627776 := root129_rup_cert (-443980067487 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G035082P00.g.lo = N3.frac (-221990033745) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-443980067490 : Int) * 549755813888 = (-221990033745 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G035082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082P00AtanValue.lo))) = q11EdgeS000G035082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G035082P00.g.hi = N3.frac (-443980067487) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-443980067487 : Int) * 1099511627776 = (-443980067487 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G035082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082P00AtanValue.hi))) = q11EdgeS000G035082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G035082P00.l.lo = N3.frac (1688804168009) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1688804168009 : Int) * 2199023255552 = (1688804168009 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P00LogValue.lo) = q11EdgeS000G035082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G035082P00.l.hi = N3.frac (1688804168011) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1688804168011 : Int) * 2199023255552 = (1688804168011 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P00LogValue.hi) = q11EdgeS000G035082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G035082P00.a.lo = N3.frac (847656492661) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (847656492661 : Int) * 549755813888 = (847656492661 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G035082P00AtanValue.lo = q11EdgeS000G035082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G035082P00.a.hi = N3.frac (423828246331) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (423828246331 : Int) * 274877906944 = (423828246331 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G035082P00AtanValue.hi = q11EdgeS000G035082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G035082P00_exact : edge (q11EdgeS000G035082X - pinnedEdge 0) q11EdgeS000G035082Y = q11EdgeS000G035082P00 := by
  rw [q11EdgeS000G035082P00U_exact]
  exact q11EdgeS000G035082P00AtU_exact

end Li2Lean.P0.Q11Data
end
